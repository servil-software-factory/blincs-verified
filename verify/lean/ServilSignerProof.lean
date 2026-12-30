/-
  ServilSignerProof.lean — End-to-end Lean 4.36.0 proof closing the `servil.rs` adapter
  seam for `crates/blincs-verify-kernels/src/servil.rs` (`#![no_std]` signer path).

  Proves that:
  1. LIVE-EXTRACTED `Blake3ServilBackend` (`SignBackend`, all 10 signer methods + all 15
     inherited `VerifyBackend` methods via standard-axiom namespace bridge) satisfies
     `SignBackendSound`, AND
  2. LIVE-EXTRACTED `ServilStreamHasher` (`StreamHasher`, all 3 streaming methods) satisfies
     `SignerStreamHasherSound`
  for EVERY `Blake3CoreSignHost` satisfying `Blake3CoreSignSound` (the 14-hook functional
  contract for the pinned `blake3-servil-core 0.21.0` public API; initialize-before-use
  is an explicit cross-crate assumption because Aeneas's stateless `Result Unit` carries
  no mutable state token), plus the constructive non-vacuity witness
  `blake3_core_sign_sound_inhabited`.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSignerVerify
import BlincsSpec
import SignerSpec
import BackendContract
import ServilVerifyProof
import SignerBridge
import SignerBackendProof

open Aeneas Aeneas.Std Result ControlFlow Error
open BlincsSpec BlincsSignerSpec BlincsFlagshipProof BlincsServilVerifyProof
open BlincsSignerBridge BlincsSignerBackendProof

set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1600000

namespace BlincsServilSignerProof

/-! ### 1. Upstream `blake3-servil-core` Signer API Contract (`Blake3CoreSignSound`) -/

/-- Exact iterative 16-byte keyed BLAKE3 chain step specification (matching upstream
    `blake3-servil-core::throughput::Compressor::compress_chains_16_strided_trunc16`). -/
def chainIter16 (k x : List UInt8) (ctr : Nat) : Nat → List UInt8
  | 0 => x
  | steps + 1 => chainIter16 k (thash16 k x 16 (UInt64.ofNat ctr)) (ctr + 1) steps

private theorem chainIter16_length (k x : List UInt8) (ctr steps : Nat) (hx : x.length = 16) :
    (chainIter16 k x ctr steps).length = 16 := by
  induction steps generalizing x ctr with
  | zero => exact hx
  | succ s ih => exact ih _ _ (thash16_length _ _ _ _)

/-- Parametric functional soundness contract extending `Blake3CoreVerifySound` with the
    2 additional public `blake3-servil-core` (`0.21.0`) batch APIs called by `servil.rs`
    (`SignBackend`):
    - `Compressor::compress_counter_range`
    - `Compressor::compress_chains_16_strided_trunc16` (functional `chainIter16` semantics
      is stated here as an explicit contract hypothesis on `0.21.0`; upstream `next` renamed
      this to `compress_chains_16_strided` and proves dispatch exactness onto its kernel hook). -/
structure Blake3CoreSignSound [host : Blake3CoreSignHost] where
  verify : @Blake3CoreVerifySound host.toBlake3CoreVerifyHost
  compressor_compress_counter_range_keyed :
    ∀ c k (inp : Slice Std.U8) (base_ctr : Std.U64) (out : Slice (Array Std.U8 32#usize)),
      verify.CompSpec c (.keyed k) → inp.val.length ≤ 64 →
      base_ctr.val + out.val.length ≤ 2 ^ 64 →
      host.compressor_compress_counter_range c inp base_ctr out ⦃ out' =>
        ∃ (hout : out'.val.length = out.val.length),
        ∀ i (hi : i < out.val.length),
          bytesToList (out'.val[i]'(by omega)) =
            thash32 k (sliceToList inp) (UInt32.ofNat inp.val.length)
              (UInt64.ofNat (base_ctr.val + i)) ⦄
  compressor_compress_chains_16_strided_trunc16_keyed :
    ∀ c k (starts : Slice (Array Std.U8 16#usize)) (base_ctr : Std.U64)
      (stride steps : Std.U32) (out : Slice (Array Std.U8 16#usize)),
      verify.CompSpec c (.keyed k) →
      out.val.length = starts.val.length →
      (∀ i, i < starts.val.length → base_ctr.val + i * stride.val + steps.val ≤ 2 ^ 64) →
      host.compressor_compress_chains_16_strided_trunc16 c starts base_ctr stride steps out ⦃ out' =>
        ∃ (hout : out'.val.length = starts.val.length),
        ∀ i (hi : i < starts.val.length),
          bytesToList (out'.val[i]'(by omega)) =
            chainIter16 k (bytesToList (starts.val[i]'hi))
              (base_ctr.val + i * stride.val) steps.val ⦄

/-! ### 2. Constructive Non-Vacuity Witness (`Blake3CoreSignSound` is Inhabited) -/

private def witnessCounterRange (c : blake3_servil_core.throughput.Compressor)
    (inp : Slice Std.U8) (base_ctr : Std.U64)
    (out : Slice (Array Std.U8 32#usize)) : Result (Slice (Array Std.U8 32#usize)) :=
  match c.mode with
  | .keyed k =>
    let xs : List (Array Std.U8 32#usize) :=
      (List.finRange out.val.length).map fun i =>
        listToByteArray 32#usize
          (thash32 k (sliceToList inp) (UInt32.ofNat inp.val.length)
            (UInt64.ofNat (base_ctr.val + i.val)))
          (thash32_length _ _ _ _)
    have hxs_len : xs.length ≤ Usize.max := by
      have h1 : xs.length = out.val.length := by simp [xs]
      rw [h1]; exact out.property
    ok (Slice.from xs hxs_len)
  | _ => fail .panic

private def witnessChainsStrided (c : blake3_servil_core.throughput.Compressor)
    (starts : Slice (Array Std.U8 16#usize)) (base_ctr : Std.U64)
    (stride steps : Std.U32) (_out : Slice (Array Std.U8 16#usize)) :
    Result (Slice (Array Std.U8 16#usize)) :=
  match c.mode with
  | .keyed k =>
    let xs : List (Array Std.U8 16#usize) :=
      (List.finRange starts.val.length).map fun i =>
        listToByteArray 16#usize
          (chainIter16 k (bytesToList (starts.val[i.val]'i.isLt))
            (base_ctr.val + i.val * stride.val) steps.val)
          (chainIter16_length _ _ _ _ (bytesToList_len16 _))
    have hxs_len : xs.length ≤ Usize.max := by
      have h1 : xs.length = starts.val.length := by simp [xs]
      rw [h1]; exact starts.property
    ok (Slice.from xs hxs_len)
  | _ => fail .panic

private def sModeToTag : blincs_verify.blake3_servil_core.Mode → blake3_servil_core.ModeTag
  | .Plain => .plain
  | .Keyed k => .keyed (bytesToList k)
  | .DeriveKey _ => .other
  | .DeriveKeyWith _ => .other

private def sCoreModeToTag : Blake3CoreMode → blake3_servil_core.ModeTag
  | .plain => .plain
  | .keyed k => .keyed k

private def sWitnessHashAsBytes (h : blake3_servil_core.Hash) : Result (Array Std.U8 32#usize) :=
  if hlen : h.bytes.length = 32 then ok (listToByteArray 32#usize h.bytes hlen) else fail .panic

private def sWitnessCompressAt (c : blake3_servil_core.throughput.Compressor)
    (s : Slice Std.U8) (ctr : Std.U64) : Result blake3_servil_core.Hash :=
  match c.mode with
  | .plain =>
    ok { bytes := wordsToBytes (blake3CompressCV IV (padBlock64 (sliceToList s))
           (UInt32.ofNat s.val.length) (u64ToUInt64 ctr) 11) }
  | .keyed k =>
    ok { bytes := thash32 k (sliceToList s) (UInt32.ofNat s.val.length) (u64ToUInt64 ctr) }
  | .other => fail .panic

private def sWitnessCompressMany {N : Std.Usize} (c : blake3_servil_core.throughput.Compressor)
    (inps : Slice (Array Std.U8 N)) (ctrs : Slice Std.U64)
    (_out : Slice (Array Std.U8 16#usize)) : Result (Slice (Array Std.U8 16#usize)) :=
  match c.mode with
  | .keyed k =>
    if hlen : inps.val.length = ctrs.val.length then
      let xs : List (Array Std.U8 16#usize) :=
        (List.finRange inps.val.length).map fun i =>
          listToByteArray 16#usize
            (thash16 k (bytesToList (inps.val[i.val]'i.isLt))
              (UInt32.ofNat N.val) (u64ToUInt64 (ctrs.val[i.val]'(by omega))))
            (thash16_length _ _ _ _)
      have hxs_len : xs.length ≤ Usize.max := by
        have h1 : xs.length = inps.val.length := by simp [xs]
        rw [h1]; exact inps.property
      ok (Slice.from xs hxs_len)
    else fail .panic
  | _ => fail .panic

private theorem sWitnessCompressMany_spec {N : Std.Usize}
    (c : blake3_servil_core.throughput.Compressor) (k : List UInt8)
    (inps : Slice (Array Std.U8 N)) (ctrs : Slice Std.U64)
    (out : Slice (Array Std.U8 16#usize))
    (hc : c.mode = sCoreModeToTag (.keyed k)) (hlen : inps.val.length = ctrs.val.length) :
    sWitnessCompressMany c inps ctrs out ⦃ out' =>
      ∃ (hout : out'.val.length = inps.val.length),
      ∀ i (hi : i < inps.val.length),
        bytesToList (out'.val[i]'(by omega)) =
          thash16 k (bytesToList (inps.val[i]'hi)) (UInt32.ofNat N.val) (u64ToUInt64 (ctrs.val[i]'(by omega))) ⦄ := by
  unfold sWitnessCompressMany; rw [hc]; simp only [sCoreModeToTag]
  split
  · apply wp_ok
    refine ⟨by simp only [Slice.from_val, List.length_map, List.length_finRange], fun i hi => ?_⟩
    simp only [Slice.from_val, List.getElem_map, List.getElem_finRange]
    exact bytesToList_listToByteArray _ _ _
  · contradiction

private def sWitnessTreeHash (th : blake3_servil_core.throughput.TreeHasher)
    (s : Slice Std.U8) : Result blake3_servil_core.Hash :=
  match th.mode with
  | .keyed k => ok { bytes := blake3Keyed k (sliceToList s) }
  | _ => fail .panic

private def sWitnessHasherFinalize (h : blake3_servil_core.incremental.Hasher) :
    Result blake3_servil_core.Hash :=
  match h.mode with
  | .keyed k => ok { bytes := blake3Keyed k h.absorbed }
  | _ => fail .panic

private theorem witnessCounterRange_spec (c : blake3_servil_core.throughput.Compressor) (k : List UInt8)
    (inp : Slice Std.U8) (base_ctr : Std.U64) (out : Slice (Array Std.U8 32#usize))
    (hc : c.mode = sCoreModeToTag (.keyed k)) :
    witnessCounterRange c inp base_ctr out ⦃ out' =>
      ∃ (hout : out'.val.length = out.val.length),
      ∀ i (hi : i < out.val.length),
        bytesToList (out'.val[i]'(by omega)) =
          thash32 k (sliceToList inp) (UInt32.ofNat inp.val.length) (UInt64.ofNat (base_ctr.val + i)) ⦄ := by
  unfold witnessCounterRange; rw [hc]; simp only [sCoreModeToTag]
  apply wp_ok
  refine ⟨by simp only [Slice.from_val, List.length_map, List.length_finRange], fun i hi => ?_⟩
  simp only [Slice.from_val, List.getElem_map, List.getElem_finRange]
  exact bytesToList_listToByteArray _ _ _

private theorem witnessChainsStrided_spec (c : blake3_servil_core.throughput.Compressor) (k : List UInt8)
    (starts : Slice (Array Std.U8 16#usize)) (base_ctr : Std.U64) (stride steps : Std.U32)
    (out : Slice (Array Std.U8 16#usize)) (hc : c.mode = sCoreModeToTag (.keyed k)) :
    witnessChainsStrided c starts base_ctr stride steps out ⦃ out' =>
      ∃ (hout : out'.val.length = starts.val.length),
      ∀ i (hi : i < starts.val.length),
        bytesToList (out'.val[i]'(by omega)) =
          chainIter16 k (bytesToList (starts.val[i]'hi)) (base_ctr.val + i * stride.val) steps.val ⦄ := by
  unfold witnessChainsStrided; rw [hc]; simp only [sCoreModeToTag]
  apply wp_ok
  refine ⟨by simp only [Slice.from_val, List.length_map, List.length_finRange], fun i hi => ?_⟩
  simp only [Slice.from_val, List.getElem_map, List.getElem_finRange]
  exact bytesToList_listToByteArray _ _ _

private def witnessSignHost : Blake3CoreSignHost := {
  init_core := ok ()
  hash_as_bytes := sWitnessHashAsBytes
  hasher_new := fun m _ => ok { mode := sModeToTag m, absorbed := [] }
  hasher_update := fun h inp => ok ({ h with absorbed := h.absorbed ++ sliceToList inp }, fun x => x)
  hasher_finalize := sWitnessHasherFinalize
  compressor_new := fun m => ok { mode := sModeToTag m }
  compressor_on_this_core := fun c => ok c
  compressor_compress_at := sWitnessCompressAt
  compressor_compress_many_at_trunc16 := @sWitnessCompressMany
  tree_hasher_new := fun m => ok { mode := sModeToTag m }
  tree_hasher_on_this_core := fun th => ok th
  tree_hasher_hash := sWitnessTreeHash
  compressor_compress_counter_range := witnessCounterRange
  compressor_compress_chains_16_strided_trunc16 := witnessChainsStrided
}

/-- Constructive proof that `Blake3CoreSignSound` is consistent and inhabited
    (strictly standard Lean axioms). -/
theorem blake3_core_sign_sound_inhabited :
    ∃ (host : Blake3CoreSignHost), Nonempty (@Blake3CoreSignSound host) := by
  let hV : @Blake3CoreVerifySound witnessSignHost.toBlake3CoreVerifyHost :=
    @Blake3CoreVerifySound.mk witnessSignHost.toBlake3CoreVerifyHost
      (fun h bs => h.bytes = bs)
      (fun c m => c.mode = sCoreModeToTag m)
      (fun th m => th.mode = sCoreModeToTag m)
      (fun h k bs => h.mode = .keyed k ∧ h.absorbed = bs)
      (by apply wp_ok; trivial)
      (fun h bs hspec hlen => by
        change sWitnessHashAsBytes h ⦃ _ => _ ⦄
        unfold sWitnessHashAsBytes
        have hlen' : h.bytes.length = 32 := by rw [hspec]; exact hlen
        simp only [hlen', ↓reduceDIte]
        apply wp_ok; rw [bytesToList_listToByteArray, hspec])
      (by apply wp_ok; rfl)
      (fun _ => by apply wp_ok; rfl)
      (fun _ _ hc => by apply wp_ok; exact hc)
      (fun c s ctr hc _ => by change sWitnessCompressAt c s ctr ⦃ _ => _ ⦄; unfold sWitnessCompressAt; rw [hc]; apply wp_ok; rfl)
      (fun c k s ctr hc _ => by change sWitnessCompressAt c s ctr ⦃ _ => _ ⦄; unfold sWitnessCompressAt; rw [hc]; apply wp_ok; rfl)
      (fun {N} c k inps ctrs out hc _ hlen _ => sWitnessCompressMany_spec c k inps ctrs out hc hlen)
      (fun _ => by apply wp_ok; rfl)
      (fun _ _ hth => by apply wp_ok; exact hth)
      (fun th k s hth => by change sWitnessTreeHash th s ⦃ _ => _ ⦄; unfold sWitnessTreeHash; rw [hth]; apply wp_ok; rfl)
      (fun _ _ => by apply wp_ok; exact ⟨rfl, rfl⟩)
      (fun k bs h inp hinv _ => by apply wp_ok; exact ⟨hinv.1, by simp [hinv.2]⟩)
      (fun k bs h hinv => by change sWitnessHasherFinalize h ⦃ _ => _ ⦄; unfold sWitnessHasherFinalize; rw [hinv.1]; apply wp_ok; simp [hinv.2])
  exact ⟨witnessSignHost, ⟨@Blake3CoreSignSound.mk witnessSignHost hV
    (fun c k inp base_ctr out hc _ _ => witnessCounterRange_spec c k inp base_ctr out hc)
    (fun c k starts base_ctr stride steps out hc _ _ => witnessChainsStrided_spec c k starts base_ctr stride steps out hc)⟩⟩

/-! ### 3. Standard-Axiom Namespace Bridge for All 15 Inherited `VerifyBackend` Methods -/

private theorem toFlagBackend_servil_eq [host : Blake3CoreSignHost] :
    toFlagBackend blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend =
      @blincs_verify.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend
        host.toBlake3CoreVerifyHost := by
  unfold toFlagBackend
    blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend
    blincs_verify.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend
  congr 1
  funext a b c
  dsimp only
  unfold blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24
    blincs_verify.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24
    blincs.blincs_verify_kernels.servil.VK_DOMAIN
    blincs_verify.blincs_verify_kernels.servil.VK_DOMAIN
  rfl

/-! ### 4. Proofs of All 10 Live-Extracted `SignBackend` Methods in `servil.rs` -/

private theorem sign_init_wp [host : Blake3CoreSignHost] (hCore : Blake3CoreSignSound) :
    blincs.blincs_verify_kernels.servil.init ⦃ _ => True ⦄ :=
  hCore.verify.init_ok

private theorem sign_compressor_new_keyed_wp [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) (k : Array Std.U8 32#usize) :
    blincs.blake3_servil_core.throughput.Compressor.new (blincs.blake3_servil_core.Mode.Keyed k) ⦃ c =>
      hCore.verify.CompSpec c (.keyed (bytesToList k)) ⦄ :=
  hCore.verify.compressor_new_keyed k

private theorem sign_thash32_single_wp {N : Std.Usize} [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) (hN : N.val ≤ 64)
    (k : Array Std.U8 32#usize) (inp : Array Std.U8 N) (ctr : Std.U64) :
    (do
      blincs.blincs_verify_kernels.servil.init
      let c ← blincs.blake3_servil_core.throughput.Compressor.new (blincs.blake3_servil_core.Mode.Keyed k)
      let c1 ← blincs.blake3_servil_core.throughput.Compressor.on_this_core c
      let s ← lift (Array.to_slice inp)
      let h ← blincs.blake3_servil_core.throughput.Compressor.compress_at c1 s ctr
      blincs.blake3_servil_core.Hash.as_bytes h) ⦃ out =>
        bytesToList out = thash32 (bytesToList k) (bytesToList inp) (UInt32.ofNat N.val) (u64ToUInt64 ctr) ⦄ := by
  step with sign_init_wp hCore
  step with sign_compressor_new_keyed_wp hCore k as ⟨c, hc⟩
  step with hCore.verify.compressor_on_this_core c _ hc as ⟨c1, hc1⟩
  simp only [Std.lift, bind_ok]
  step with hCore.verify.compressor_compress_at_keyed c1 _ inp.to_slice ctr hc1 (by simpa using hN) as ⟨h, hh⟩
  step with hCore.verify.hash_as_bytes_spec h _ hh (thash32_length _ _ _ _) as ⟨out, hout⟩
  have hlen : inp.to_slice.val.length = N.val := by simp
  have hsl : sliceToList inp.to_slice = bytesToList inp := by simp [sliceToList, bytesToList]
  rw [hout, hsl, hlen]

private theorem u8_or_xor_eq_zero_iff_s (d x y : Std.U8) :
    (d ||| (x ^^^ y)) = 0#u8 ↔ d = 0#u8 ∧ x = y := by
  constructor
  · intro h
    have hbv : (d.bv ||| (x.bv ^^^ y.bv)) = 0#8 := congrArg UScalar.bv h
    have hd : d.bv = 0#8 := by bv_decide
    have hxy : x.bv = y.bv := by bv_decide
    exact ⟨by cases d; exact congrArg UScalar.mk hd, by cases x; cases y; exact congrArg UScalar.mk hxy⟩
  · rintro ⟨hd, hxy⟩
    subst hd; subst hxy
    have hbv : ∀ b : BitVec 8, (0#8 ||| (b ^^^ b)) = 0#8 := by bv_decide
    cases x with | mk bv => exact congrArg UScalar.mk (hbv bv)

private theorem servil_ct_eq_16_spec [Blake3CoreSignHost] (a b : Array Std.U8 16#usize) :
    blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.ct_eq_16 a b ⦃ eq =>
      eq = (bytesToList a == bytesToList b) ⦄ := by
  unfold blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.ct_eq_16
  have hloop :
      blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.ct_eq_16_loop
        a b 0#u8 0#usize ⦃ diff => (diff = 0#u8 ↔ bytesToList a = bytesToList b) ⦄ := by
    unfold blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.ct_eq_16_loop
    apply loop.spec (measure := fun p => 16 - p.2.val)
      (inv := fun p => ∃ (_ : p.2.val ≤ 16),
        (p.1 = 0#u8 ↔ ∀ k (hk : k < p.2.val),
          a.val[k]'(by have := a.property; have h16 : (16#usize).val = 16 := rfl; omega) =
          b.val[k]'(by have := b.property; have h16 : (16#usize).val = 16 := rfl; omega)))
    · intro ⟨diff, i⟩ ⟨hi_le, hiff⟩
      unfold blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.ct_eq_16_loop.body
      by_cases hlt : i < 16#usize
      · simp only [hlt, ↓reduceIte]
        have hi_lt : i.val < 16 := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        simp only [Std.lift, bind_ok]
        step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by show 16 - i1.val < 16 - i.val; omega⟩
        rw [u8_or_xor_eq_zero_iff_s, hiff]
        constructor
        · rintro ⟨hprev, hcur⟩ k hk
          by_cases hki : k = i.val
          · subst hki; rw [← hx, ← hy, hcur]
          · exact hprev k (by show k < i.val; omega)
        · intro hall
          exact ⟨fun k hk => hall k (by have : k < i.val := hk; omega), by rw [hx, hy]; exact hall i.val (by omega)⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        show diff = 0#u8 ↔ bytesToList a = bytesToList b
        have hieq : i.val = 16 := by scalar_tac
        rw [hiff]
        constructor
        · intro hall
          apply List.ext_getElem
          · simp [bytesToList]
          · intro k hk1 _
            have hk : k < 16 := by simp [bytesToList] at hk1; exact hk1
            simp only [bytesToList, List.getElem_map]
            exact congrArg u8ToUInt8 (hall k (by show k < i.val; omega))
        · intro heq k hk
          have hk16 : k < 16 := by have : k < i.val := hk; omega
          have hk1 : k < (bytesToList a).length := by rw [bytesToList_len16]; omega
          have hk2 : k < (bytesToList b).length := by rw [bytesToList_len16]; omega
          have h1 := congrArg (fun l => l[k]?) heq
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.some.injEq] at h1
          simp only [bytesToList, List.getElem_map] at h1
          exact UScalar.eq_of_val_eq (congrArg UInt8.toNat h1)
    · exact ⟨by scalar_tac, ⟨fun _ _ hk => by scalar_tac, fun _ => rfl⟩⟩
  step with hloop as ⟨diff, hdiff⟩
  have hbb : blincs.core.hint.black_box diff ⦃ d => d = diff ⦄ := by
    unfold blincs.core.hint.black_box; apply wp_ok; rfl
  step with hbb as ⟨diff1, hdiff1⟩
  subst hdiff1
  by_cases heq : bytesToList a = bytesToList b
  · simp [heq, hdiff.mpr heq]
  · have hne : diff1 ≠ 0#u8 := fun hz => heq (hdiff.mp hz)
    simp [heq, hne]

private theorem chains_strided_wp {M : Std.Usize} [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (p : Array Std.U8 32#usize) (starts : Array (Array Std.U8 16#usize) M)
    (base_ctr : Std.U64) (stride steps : Std.U32)
    (hbound : ∀ i, i < M.val → base_ctr.val + i * stride.val + steps.val ≤ 2 ^ 64) :
    (do
      blincs.blincs_verify_kernels.servil.init
      let a := Array.repeat 16#usize 0#u8
      let out := Array.repeat M a
      let c ← blincs.blake3_servil_core.throughput.Compressor.new (blincs.blake3_servil_core.Mode.Keyed p)
      let c1 ← blincs.blake3_servil_core.throughput.Compressor.on_this_core c
      let s ← lift (Array.to_slice starts)
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let s2 ← blincs.blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16
        c1 s base_ctr stride steps s1
      ok (to_slice_mut_back s2)) ⦃ out =>
        ∀ i (hi : i < M.val),
          bytesToList (out.val[i]'(by rw [out.property]; exact hi)) =
            chainIter16 (bytesToList p)
              (bytesToList (starts.val[i]'(by rw [starts.property]; exact hi)))
              (base_ctr.val + i * stride.val) steps.val ⦄ := by
  step with sign_init_wp hCore
  step with sign_compressor_new_keyed_wp hCore p as ⟨c, hc⟩
  step with hCore.verify.compressor_on_this_core c _ hc as ⟨c1, hc1⟩
  simp only [Std.lift, bind_ok]
  change (do
    let s2 ← host.compressor_compress_chains_16_strided_trunc16 c1 starts.to_slice base_ctr stride steps
      (Array.repeat M (Array.repeat 16#usize 0#u8)).to_slice
    ok ((Array.repeat M (Array.repeat 16#usize 0#u8)).from_slice s2)) ⦃ _ => _ ⦄
  step with hCore.compressor_compress_chains_16_strided_trunc16_keyed c1 _ starts.to_slice base_ctr stride steps
    (Array.repeat M (Array.repeat 16#usize 0#u8)).to_slice hc1 (by simp)
    (fun i hi => hbound i (by simpa using hi)) as ⟨s2, hs2_len, hs2_elem⟩
  intro i hi
  have hs2_m : s2.val.length = M.val := by simpa using hs2_len
  have hval := Array.from_slice_val (Array.repeat M (Array.repeat 16#usize 0#u8)) s2 hs2_m
  have hi_s : i < starts.to_slice.val.length := by simpa using hi
  simpa [hval] using hs2_elem i hi_s

private theorem flatMap_arr32_len (xs : List (Array Std.U8 32#usize)) :
    (xs.flatMap Array.val).length = 32 * xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, a.property, ih, List.length_cons]
    have h32 : (32#usize).val = 32 := rfl; omega

private theorem flatMap_arr32_drop (xs : List (Array Std.U8 32#usize)) (k : Nat) :
    (xs.flatMap Array.val).drop (32 * k) = (xs.drop k).flatMap Array.val := by
  induction xs generalizing k with
  | nil => simp
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have h32 : a.val.length = 32 := a.property
      simp only [List.flatMap_cons, List.drop_succ_cons]
      rw [show 32 * (k' + 1) = a.val.length + 32 * k' by omega, List.drop_append,
          List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      exact ih k'

private theorem flatMap_arr32_drop_take16 (xs : List (Array Std.U8 32#usize)) (c : Nat)
    (hc : c / 2 < xs.length) :
    ((xs.flatMap Array.val).drop (c * 16)).take 16 =
      if c % 2 == 0 then (xs[c / 2]'hc).val.take 16
      else (xs[c / 2]'hc).val.drop 16 := by
  have hd : xs.drop (c / 2) = xs[c / 2] :: xs.drop (c / 2 + 1) := List.drop_eq_getElem_cons hc
  have h32 : (xs[c / 2]'hc).val.length = 32 := Array.property _
  by_cases hev : c % 2 = 0
  · have hmul : c * 16 = 32 * (c / 2) := by omega
    rw [hmul, flatMap_arr32_drop, hd, List.flatMap_cons, List.take_append_of_le_length (by omega)]
    simp [hev]
  · have hmul : c * 16 = 32 * (c / 2) + 16 := by omega
    rw [hmul, ← List.drop_drop, flatMap_arr32_drop, hd, List.flatMap_cons,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
        List.take_of_length_le (by rw [List.length_drop]; omega)]
    simp [hev]

private theorem prf_pairs_wp {M2 M : Std.Usize} [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (sk_tree : Array Std.U8 32#usize) (base_ctr : Std.U64)
    (hM2 : M2.val = 2 * M.val) (hM_le : 32 * M.val ≤ Usize.max)
    (hctr : base_ctr.val + M.val ≤ 2 ^ 64) :
    (do
      blincs.blincs_verify_kernels.servil.init
      let a := Array.repeat 16#usize 0#u8
      let out := Array.repeat M2 a
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let (s1, as_flattened_mut_back) ← blincs.core.slice.SliceArray.as_flattened_mut s
      let ((pairs, s2), as_chunks_mut_back) ← blincs.core.slice.Slice.as_chunks_mut 32#usize s1
      let c ← blincs.blake3_servil_core.throughput.Compressor.new (blincs.blake3_servil_core.Mode.Keyed sk_tree)
      let c1 ← blincs.blake3_servil_core.throughput.Compressor.on_this_core c
      let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (s4, index_mut_back) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 32#usize)) pairs { «end» := M }
      let s5 ← blincs.blake3_servil_core.throughput.Compressor.compress_counter_range c1 s3 base_ctr s4
      let pairs1 := index_mut_back s5
      let s6 := as_chunks_mut_back (pairs1, s2)
      let s7 := as_flattened_mut_back s6
      ok (to_slice_mut_back s7)) ⦃ out =>
        ∀ k (hk : k < M2.val),
          bytesToList (out.val[k]'(by rw [out.property]; exact hk)) =
            if k % 2 == 0 then prfPairLo (bytesToList sk_tree) (base_ctr.val + k / 2)
            else prfPairHi (bytesToList sk_tree) (base_ctr.val + k / 2) ⦄ := by
  step with sign_init_wp hCore
  simp only [Std.lift, bind_ok]
  let out0 := Array.repeat M2 (Array.repeat 16#usize 0#u8)
  have hflat_len : (out0.to_slice.val.flatMap Array.val).length = 32 * M.val := by
    have h16 : ∀ xs : List (Array Std.U8 16#usize), (xs.flatMap Array.val).length = 16 * xs.length := by
      intro xs; induction xs with | nil => simp | cons x r ih => simp [List.flatMap_cons, x.property, ih]; omega
    have hv : out0.to_slice.val = out0.val := by simp
    rw [hv, h16, out0.property, hM2]; omega
  have hflat_le : (out0.to_slice.val.flatMap Array.val).length ≤ Usize.max := by rw [hflat_len]; exact hM_le
  have hflat_ok : blincs.core.slice.SliceArray.as_flattened_mut out0.to_slice ⦃ p =>
      p.1.val.length = 32 * M.val ∧
      ∀ flat' : Slice Std.U8, flat'.val.length = 32 * M.val →
        ∃ (_ : (p.2 flat').val.length = M2.val),
        ∀ k (hk : k < M2.val),
          ((p.2 flat').val[k]'(by omega)).val = (flat'.val.drop (k * 16)).take 16 ⦄ := by
    unfold blincs.core.slice.SliceArray.as_flattened_mut
    simp only [hflat_le, ↓reduceDIte]; apply wp_ok
    refine ⟨by simpa using hflat_len, fun flat' hfl' => ?_⟩
    have h16 : 0 < (16#usize).val := by decide
    simp only [h16, ↓reduceDIte, Slice.from_val]
    have hcl := (BlincsVerifyCoreHelpers.chunkListAux_lengths 16#usize h16 flat'.val).1
    have hcl_m2 : (BlincsVerifyCoreHelpers.chunkListAux 16#usize h16 flat'.val).1.length = M2.val := by
      rw [hcl, hfl']; have : (16#usize).val = 16 := rfl; rw [this]; omega
    refine ⟨hcl_m2, fun k hk => ?_⟩
    have hg := BlincsVerifyCoreHelpers.chunkListAux_fst_getElem 16#usize h16 flat'.val k (by omega)
    simpa using hg
  change (do
    let (s1, as_flattened_mut_back) ← blincs.core.slice.SliceArray.as_flattened_mut out0.to_slice
    let ((pairs, s2), as_chunks_mut_back) ← blincs.core.slice.Slice.as_chunks_mut 32#usize s1
    let c ← blincs.blake3_servil_core.throughput.Compressor.new (blincs.blake3_servil_core.Mode.Keyed sk_tree)
    let c1 ← blincs.blake3_servil_core.throughput.Compressor.on_this_core c
    let (s4, index_mut_back) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 32#usize)) pairs { «end» := M }
    let s5 ← blincs.blake3_servil_core.throughput.Compressor.compress_counter_range c1 (Std.Array.empty Std.U8).to_slice base_ctr s4
    let pairs1 := index_mut_back s5
    let s6 := as_chunks_mut_back (pairs1, s2)
    let s7 := as_flattened_mut_back s6
    ok (out0.from_slice s7)) ⦃ _ => _ ⦄
  step with hflat_ok as ⟨s1, flat_back, hs1_len, hflat_back⟩
  have hchunks_ok : blincs.core.slice.Slice.as_chunks_mut 32#usize s1 ⦃ p =>
      p.1.1.val.length = M.val ∧ p.1.2.val = [] ∧
      ∀ (pairs' : Slice (Array Std.U8 32#usize)), pairs'.val.length = M.val →
        (p.2 (pairs', p.1.2)).val = pairs'.val.flatMap Array.val ⦄ := by
    unfold blincs.core.slice.Slice.as_chunks_mut
    have h32 : 0 < (32#usize).val := by decide
    simp only [h32, ↓reduceDIte]; apply wp_ok
    have hcl := BlincsVerifyCoreHelpers.chunkListAux_lengths 32#usize h32 s1.val
    have h32v : (32#usize).val = 32 := rfl
    have hrem0 : (BlincsVerifyCoreHelpers.chunkListAux 32#usize h32 s1.val).2.length = 0 := by
      rw [hcl.2, hs1_len, h32v]; omega
    have hrem_nil : (BlincsVerifyCoreHelpers.chunkListAux 32#usize h32 s1.val).2 = [] :=
      List.eq_nil_of_length_eq_zero hrem0
    refine ⟨by simp [hcl.1, hs1_len, h32v], by simp [hrem_nil], fun pairs' hp' => ?_⟩
    dsimp only
    split
    · simp [Slice.from_val, hrem_nil]
    · next hnot =>
      exfalso; apply hnot
      simp only [Slice.from_val, hrem_nil, List.append_nil, flatMap_arr32_len, hp']
      exact hM_le
  step with hchunks_ok as ⟨pairs, rem, chunks_back, hp_len, hrem_nil, hchunks_back⟩
  step with sign_compressor_new_keyed_wp hCore sk_tree as ⟨c, hc⟩
  step with hCore.verify.compressor_on_this_core c _ hc as ⟨c1, hc1⟩
  have hidx_spec : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      { «end» := M } pairs ⦃ p =>
        p.1.val.length = M.val ∧
        ∀ s5 : Slice (Array Std.U8 32#usize), s5.val.length = M.val → (p.2 s5).val = s5.val ⦄ := by
    have hs := core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := M } pairs
      (by simp [Slice.length, hp_len])
    step with hs as ⟨p, hp_eq, hp_l, hiback⟩
    refine ⟨by simpa [Slice.length] using hp_l, fun s5 hs5 => ?_⟩
    rw [hiback s5]
    apply List.ext_getElem
    · rw [List.length_setSlice!, hp_len, hs5]
    · intro i hi1 hi2
      have hi : i < pairs.val.length := by rw [List.length_setSlice!] at hi1; exact hi1
      simpa using List.getElem_setSlice!_middle pairs.val s5.val 0 i ⟨Nat.zero_le i, by omega, hi⟩
  step with hidx_spec as ⟨s4, iback, hs4_len, hiback⟩
  step with hCore.compressor_compress_counter_range_keyed c1 _ (Std.Array.empty Std.U8).to_slice base_ctr s4
    hc1 (by simp) (by omega) as ⟨s5, hs5_len, hs5_elem⟩
  have hp1_val : (iback s5).val = s5.val := hiback s5 (by omega)
  have hp1_len : (iback s5).val.length = M.val := by rw [hp1_val]; omega
  have hs6_val : (chunks_back (iback s5, rem)).val = s5.val.flatMap Array.val := by
    rw [hchunks_back (iback s5) hp1_len, hp1_val]
  have hs6_len : (chunks_back (iback s5, rem)).val.length = 32 * M.val := by
    rw [hs6_val, flatMap_arr32_len]; omega
  obtain ⟨hs7_len, hs7_elem⟩ := hflat_back (chunks_back (iback s5, rem)) hs6_len
  have hout_val := Array.from_slice_val out0 (flat_back (chunks_back (iback s5, rem))) hs7_len
  intro k hk
  have h1 : (out0.from_slice (flat_back (chunks_back (iback s5, rem)))).val[k]'(by rw [Array.property]; exact hk) =
      (flat_back (chunks_back (iback s5, rem))).val[k]'(by omega) := by simp [hout_val]
  have h2 := hs7_elem k hk
  rw [hs6_val, flatMap_arr32_drop_take16 s5.val k (by omega)] at h2
  have h3 := hs5_elem (k / 2) (by omega)
  have hemp_val : (Std.Array.empty Std.U8).val = [] :=
    List.eq_nil_of_length_eq_zero (Std.Array.empty Std.U8).property
  have hemp : sliceToList (Std.Array.empty Std.U8).to_slice = [] := by simp [sliceToList, hemp_val]
  have hemp_len : (Std.Array.empty Std.U8).to_slice.val.length = 0 := by simp [hemp_val]
  rw [hemp, hemp_len] at h3
  unfold bytesToList at h3 ⊢
  rw [h1, h2]
  by_cases hev : k % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte, List.map_take, prfPairLo]
    rw [h3]; rfl
  · simp only [hev, beq_iff_eq, ↓reduceIte, List.map_drop, prfPairHi]
    rw [h3]; rfl

private theorem setSlice_at_eq_s {α : Type _} (base patch : List α) (off : Nat)
    (hfit : off + patch.length ≤ base.length) :
    base.setSlice! off patch = base.take off ++ patch ++ base.drop (off + patch.length) := by
  apply List.ext_getElem
  · rw [List.length_setSlice!, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
  · intro i hi1 _
    have hi : i < base.length := by rw [List.length_setSlice!] at hi1; exact hi1
    by_cases h1 : i < off
    · rw [List.getElem_setSlice!_prefix base patch off i ⟨h1, hi⟩]
      rw [List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
          List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    · by_cases h2 : i < off + patch.length
      · rw [List.getElem_setSlice!_middle base patch off i ⟨by omega, by omega, hi⟩]
        rw [List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
            List.getElem_append_right (by rw [List.length_take]; omega)]
        congr 1; rw [List.length_take]; omega
      · rw [List.getElem_setSlice!_suffix base patch off i ⟨by omega, hi⟩]
        rw [List.getElem_append_right (by rw [List.length_append, List.length_take]; omega), List.getElem_drop]
        congr 1; rw [List.length_append, List.length_take]; omega

private theorem u8ToUInt8_cast_usize_s (n : Std.Usize) (hn : n.val ≤ 255) :
    u8ToUInt8 (UScalar.cast .U8 n) = UInt8.ofNat n.val := by
  have hv : (UScalar.cast .U8 n).val = n.val := by
    rw [UScalar.cast_val_eq]; change n.val % 256 = n.val; omega
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (UScalar.cast .U8 n).val = n.val % 256; rw [hv]; omega

private theorem array_set_zero_val {n : Std.Usize} (a : Array Std.U8 n) (i : Std.Usize)
    (b : Array Std.U8 n) (hb : b = a.set i 0#u8) :
    b.val = a.val.set i.val 0#u8 := by
  rw [hb]; exact Array.set_val_eq a i 0#u8

private theorem salt_buf_take_eq (N : Std.Usize) (hN10 : 10 ≤ N.val)
    (ctx msg : Slice Std.U8) (prefix_len tot : Std.Usize)
    (hctx : ctx.val.length ≤ 255)
    (hpref : prefix_len.val = 10 + ctx.val.length)
    (htot : tot.val = prefix_len.val + msg.val.length)
    (htot_le : tot.val ≤ N.val)
    (buf1 buf2 buf3 buf4 : Array Std.U8 N)
    (hb1 : buf1.val = (Array.repeat N 0#u8).val.set 8 0#u8)
    (hb2 : buf2.val = buf1.val.set 9 (UScalar.cast .U8 (Slice.len ctx)))
    (hb3 : buf3.val = buf2.val.setSlice! 10 ctx.val)
    (hb4 : buf4.val = buf3.val.setSlice! prefix_len.val msg.val) :
    (buf4.val.take tot.val).map u8ToUInt8 = saltFrame (sliceToList ctx) (sliceToList msg) := by
  have hlen0 : (Array.repeat N 0#u8).val.length = N.val := Array.property _
  have hlen2 : buf2.val.length = N.val := by rw [hb2, List.length_set, hb1, List.length_set, hlen0]
  have hlen3 : buf3.val.length = N.val := by rw [hb3, List.length_setSlice!, hlen2]
  have htake10 : buf2.val.take 10 =
      [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, UScalar.cast .U8 (Slice.len ctx)] := by
    apply List.ext_getElem
    · simp [hlen2]; omega
    · intro i hi1 hi2
      have hi : i < 10 := by simp at hi2; omega
      rw [List.getElem_take]
      by_cases h9 : i = 9
      · subst h9; simp [hb2, hb1]
      · have hi9 : i < 9 := by omega
        have hget0 : (Array.repeat N 0#u8).val[i]'(by omega) = 0#u8 := by
          simp [Array.repeat_val]
        have hget2 : buf2.val[i]'(by omega) = 0#u8 := by
          simp only [hb2, List.getElem_set_ne (by omega : 9 ≠ i)]
          by_cases h8 : i = 8
          · subst h8; simp only [hb1, List.getElem_set_self]
          · simp only [hb1, List.getElem_set_ne (by omega : 8 ≠ i), hget0]
        rw [hget2]
        have : ∀ j (hj : j < 9),
            ([0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, UScalar.cast .U8 (Slice.len ctx)] : List Std.U8)[j]'(by simp; omega) = 0#u8 := by
          intro j hj; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
        exact (this i hi9).symm
  have hbuf4 : buf4.val.take tot.val =
      [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, UScalar.cast .U8 (Slice.len ctx)] ++ ctx.val ++ msg.val := by
    rw [hb4, setSlice_at_eq_s buf3.val msg.val prefix_len.val (by omega)]
    rw [hb3, setSlice_at_eq_s buf2.val ctx.val 10 (by omega)]
    have h1 : (buf2.val.take 10 ++ ctx.val ++ buf2.val.drop (10 + ctx.val.length)).take prefix_len.val =
        buf2.val.take 10 ++ ctx.val := by
      rw [List.take_append_of_le_length (by simp [hlen2]; omega),
          List.take_of_length_le (by simp [hlen2]; omega)]
    rw [h1, htake10]
    rw [List.take_append_of_le_length (by simp; omega),
        List.take_of_length_le (by simp; omega)]
  rw [hbuf4, List.map_append, List.map_append]
  simp only [List.map_cons, List.map_nil, saltFrame, ctxFrame, sliceToList, List.replicate]
  have h0 : u8ToUInt8 0#u8 = (0 : UInt8) := rfl
  have h1 : u8ToUInt8 (UScalar.cast .U8 (Slice.len ctx)) = UInt8.ofNat ctx.val.length :=
    u8ToUInt8_cast_usize_s (Slice.len ctx) (by simpa [Slice.len] using hctx)
  simp only [h0, h1, List.length_map, List.cons_append, List.nil_append]

private theorem copy_from_slice_wp_s {T : Type _} (inst : core.marker.Copy T) (dst src : Slice T)
    (hlen : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice inst dst src ⦃ r => r = src ⦄ := by
  have heq : dst.len = src.len := UScalar.eq_of_val_eq (by simp [Slice.len, hlen])
  simp [core.slice.Slice.copy_from_slice, heq]

private theorem array_index_mut_range_wp_s {T : Type _} {n : Std.Usize} [Inhabited T]
    (a : Array T n) (lo hi : Std.Usize) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ n.val) :
    core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice T))
      a { start := lo, «end» := hi } ⦃ p =>
        p.1.val.length = hi.val - lo.val ∧
        ∀ s' : Slice T, (p.2 s').val = a.val.setSlice! lo.val s'.val ⦄ := by
  have hspec := Array.index_mut_SliceIndexRangeUsizeSlice.step a { start := lo, «end» := hi }
    hlo (by simpa [a.property] using hhi)
  step with hspec as ⟨p, _, hlen, hback⟩
  exact ⟨hlen, hback⟩

private theorem slice_index_range_to_raw_wp_s {T : Type _}
    (s : Slice T) (hi : Std.Usize) (hhi : hi.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := hi } s ⦃ sub =>
      sub.val = s.val.take hi.val ⦄ := by
  have hspec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := hi } s hhi
  step with hspec as ⟨sub, hsub⟩
  rw [hsub]; simp [List.slice]

private theorem sign_tree_hasher_new_keyed_wp [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) (k : Array Std.U8 32#usize) :
    blincs.blake3_servil_core.throughput.TreeHasher.new (blincs.blake3_servil_core.Mode.Keyed k) ⦃ th =>
      hCore.verify.TreeSpec th (.keyed (bytesToList k)) ⦄ :=
  hCore.verify.tree_hasher_new_keyed k

private theorem sign_hasher_new_keyed_wp [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) (k : Array Std.U8 32#usize) (hint : Option Std.U64) :
    blincs.blake3_servil_core.incremental.Hasher.new (blincs.blake3_servil_core.Mode.Keyed k) hint ⦃ h =>
      hCore.verify.HasherSpec h (bytesToList k) [] ⦄ :=
  hCore.verify.hasher_new_keyed k hint

private theorem servil_hash_d_salt_framed_spec [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (k_in : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (hctx : ctx.val.length ≤ 255)
    (_hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (htot_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.hash_d_salt_framed
      k_in ctx msg ⦃ out =>
        bytesToList out = blake3Keyed (bytesToList k_in) (saltFrame (sliceToList ctx) (sliceToList msg)) ⦄ := by
  unfold blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.hash_d_salt_framed
  have hle255 : Slice.len ctx <= 255#usize := by
    have : (Slice.len ctx).val = ctx.val.length := rfl; scalar_tac
  simp only [hle255, massert, ↓reduceIte, bind_ok]
  step with sign_init_wp hCore
  step as ⟨prefix_len, hpref⟩
  step as ⟨tot, htot⟩
  have htot_eq : tot.val = 10 + ctx.val.length + msg.val.length := by
    have hc : (Slice.len ctx).val = ctx.val.length := rfl
    have hm : (Slice.len msg).val = msg.val.length := rfl; omega
  by_cases h64 : tot <= 64#usize
  · simp only [h64, ↓reduceIte]
    have htot64 : tot.val ≤ 64 := by scalar_tac
    step as ⟨blk1, hblk1⟩
    simp only [Std.lift, bind_ok]
    step as ⟨blk2, hblk2⟩
    step with array_index_mut_range_wp_s blk2 10#usize prefix_len (by scalar_tac) (by scalar_tac)
      as ⟨r0, r0_back, hr0_len, hr0_back⟩
    step with copy_from_slice_wp_s core.marker.CopyU8 r0 ctx (by simp [hr0_len]; scalar_tac) as ⟨c0, hc0⟩
    rw [hc0]
    step with array_index_mut_range_wp_s (r0_back ctx) prefix_len tot (by scalar_tac) (by scalar_tac)
      as ⟨r1, r1_back, hr1_len, hr1_back⟩
    step with copy_from_slice_wp_s core.marker.CopyU8 r1 msg (by simp [hr1_len]; scalar_tac) as ⟨c1, hc1⟩
    rw [hc1]
    step with sign_compressor_new_keyed_wp hCore k_in as ⟨comp, hcomp⟩
    step with hCore.verify.compressor_on_this_core comp _ hcomp as ⟨comp1, hcomp1⟩
    step with slice_index_range_to_raw_wp_s (r1_back msg).to_slice tot (by simp; scalar_tac) as ⟨s4, hs4⟩
    have hs4_len : s4.val.length = tot.val := by rw [hs4, List.length_take]; simp; omega
    step with hCore.verify.compressor_compress_at_keyed comp1 _ s4 0#u64 hcomp1 (by omega) as ⟨h, hh⟩
    step with hCore.verify.hash_as_bytes_spec h _ hh (thash32_length _ _ _ _) as ⟨out, hout⟩
    have hs4_frame : sliceToList s4 = saltFrame (sliceToList ctx) (sliceToList msg) := by
      unfold sliceToList
      have hs4' : s4.val = (r1_back msg).val.take tot.val := by simpa using hs4
      rw [hs4']
      exact salt_buf_take_eq 64#usize (by decide) ctx msg prefix_len tot hctx
        (by have : (Slice.len ctx).val = ctx.val.length := rfl; omega)
        (by have : (Slice.len msg).val = msg.val.length := rfl; omega)
        htot64 blk1 blk2 (r0_back ctx) (r1_back msg)
        (array_set_zero_val _ 8#usize blk1 (by with_reducible exact hblk1))
        (by rw [hblk2]; exact Array.set_val_eq _ 9#usize _)
        (hr0_back ctx) (hr1_back msg)
    have hflen : (saltFrame (sliceToList ctx) (sliceToList msg)).length = s4.val.length := by
      rw [← hs4_frame, sliceToList_length]
    rw [hout, hs4_frame, ← hflen, blake3Keyed_le64_eq_thash32 _ _ (by omega)]; rfl
  · simp only [h64, ↓reduceIte]
    by_cases h1024 : tot <= 1024#usize
    · simp only [h1024, ↓reduceIte]
      have htot1024 : tot.val ≤ 1024 := by scalar_tac
      step as ⟨buf1, hbuf1⟩
      simp only [Std.lift, bind_ok]
      step as ⟨buf2, hbuf2⟩
      step with array_index_mut_range_wp_s buf2 10#usize prefix_len (by scalar_tac) (by scalar_tac)
        as ⟨r0, r0_back, hr0_len, hr0_back⟩
      step with copy_from_slice_wp_s core.marker.CopyU8 r0 ctx (by simp [hr0_len]; scalar_tac) as ⟨c0, hc0⟩
      rw [hc0]
      step with array_index_mut_range_wp_s (r0_back ctx) prefix_len tot (by scalar_tac) (by scalar_tac)
        as ⟨r1, r1_back, hr1_len, hr1_back⟩
      step with copy_from_slice_wp_s core.marker.CopyU8 r1 msg (by simp [hr1_len]; scalar_tac) as ⟨c1, hc1⟩
      rw [hc1]
      step with sign_tree_hasher_new_keyed_wp hCore k_in as ⟨th, hth⟩
      step with hCore.verify.tree_hasher_on_this_core th _ hth as ⟨th1, hth1⟩
      step with slice_index_range_to_raw_wp_s (r1_back msg).to_slice tot (by simp; scalar_tac) as ⟨s4, hs4⟩
      step with hCore.verify.tree_hasher_hash_keyed th1 _ s4 hth1 as ⟨h, hh⟩
      step with hCore.verify.hash_as_bytes_spec h _ hh (blake3Keyed_length _ _) as ⟨out, hout⟩
      have hs4_frame : sliceToList s4 = saltFrame (sliceToList ctx) (sliceToList msg) := by
        unfold sliceToList
        have hs4' : s4.val = (r1_back msg).val.take tot.val := by simpa using hs4
        rw [hs4']
        exact salt_buf_take_eq 1024#usize (by decide) ctx msg prefix_len tot hctx
          (by have : (Slice.len ctx).val = ctx.val.length := rfl; omega)
          (by have : (Slice.len msg).val = msg.val.length := rfl; omega)
          htot1024 buf1 buf2 (r0_back ctx) (r1_back msg)
          (array_set_zero_val _ 8#usize buf1 (by with_reducible exact hbuf1))
          (by rw [hbuf2]; exact Array.set_val_eq _ 9#usize _)
          (hr0_back ctx) (hr1_back msg)
      rw [hout, hs4_frame]
    · simp only [h1024, ↓reduceIte, Std.lift, bind_ok]
      have htot_lt64 : tot.val < 2 ^ 64 := by
        have hmax : Usize.max ≤ 2 ^ 64 - 1 := by
          rcases System.Platform.numBits_eq with hbits | hbits <;>
            simp [Usize.max, Usize.numBits, hbits]
        omega
      step with sign_hasher_new_keyed_wp hCore k_in (some (UScalar.cast .U64 tot)) as ⟨h0, hh0⟩
      step with hCore.verify.hasher_update_keyed (bytesToList k_in) [] h0
        (Array.make 10#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
          UScalar.cast .U8 (Slice.len ctx)]).to_slice hh0 (by simp)
        as ⟨h1, hb1, hh1⟩
      step with hCore.verify.hasher_update_keyed (bytesToList k_in) _ (hb1 h1) ctx hh1
        (by simp [sliceToList]; omega) as ⟨h3, hb3, hh3⟩
      step with hCore.verify.hasher_update_keyed (bytesToList k_in) _ (hb3 h3) msg hh3
        (by simp [sliceToList]; omega) as ⟨h5, hb5, hh5⟩
      step with hCore.verify.hasher_finalize_keyed (bytesToList k_in) _ (hb5 h5) hh5 as ⟨h7, hh7⟩
      step with hCore.verify.hash_as_bytes_spec h7 _ hh7 (blake3Keyed_length _ _) as ⟨out, hout⟩
      have hhdr : sliceToList (Array.make 10#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
          UScalar.cast .U8 (Slice.len ctx)]).to_slice =
          List.replicate 8 (0 : UInt8) ++ [0, UInt8.ofNat (sliceToList ctx).length] := by
        unfold sliceToList
        simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val,
          List.map_cons, List.map_nil, List.length_map, List.replicate, List.cons_append, List.nil_append]
        have h0 : u8ToUInt8 0#u8 = 0 := rfl
        rw [h0, u8ToUInt8_cast_usize_s (Slice.len ctx) (by simpa [Slice.len] using hctx)]; rfl
      rw [hout]
      simp only [List.nil_append, hhdr, saltFrame, ctxFrame, List.append_assoc]

/-! ### 5. Main Signer Seam-Closure Theorem (`rust_servil_sign_backend_sound`) -/

/-- **Main Signer Seam-Closure Theorem:** For EVERY `Blake3CoreSignHost` satisfying
    `Blake3CoreSignSound` (the 14-hook functional contract for `blake3-servil-core 0.21.0`),
    the LIVE-EXTRACTED `crates/blincs-verify-kernels/src/servil.rs` (`Blake3ServilBackend`)
    provably satisfies the complete `SignBackendSound` contract (all 15 `VerifyBackend` +
    all 10 `SignBackend` methods). -/
theorem rust_servil_sign_backend_sound [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) :
    SignBackendSound blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend :=
  { verify_sound := by
      change VerifyBackendSound (toFlagBackend blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend)
      rw [toFlagBackend_servil_eq]
      exact @rust_servil_verify_backend_sound host.toBlake3CoreVerifyHost hCore.verify
    thash32_in4_spec := fun k inp ctr => sign_thash32_single_wp hCore (by decide) k inp ctr
    thash32_in32_spec := fun k inp ctr => sign_thash32_single_wp hCore (by decide) k inp ctr
    thash32_in36_spec := fun k inp ctr => sign_thash32_single_wp hCore (by decide) k inp ctr
    hash_d_salt_framed_spec := servil_hash_d_salt_framed_spec hCore
    ct_eq_16_spec := servil_ct_eq_16_spec
    fors_prf_4_spec := fun sk base_ctr hctr => by
      have h := Std.WP.spec_mono
        (prf_pairs_wp (M := 2#usize) (M2 := 4#usize) hCore sk base_ctr (by decide)
          (by have := usize_max_ge; have h2 : (2#usize).val = 2 := rfl; omega)
          (by have h2 : (2#usize).val = 2 := rfl; omega))
        (fun out hout (k : Nat) (hk : k < 4) => hout k hk)
      change (blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.fors_prf_4 sk base_ctr) ⦃ _ => _ ⦄
      unfold blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.fors_prf_4
      with_reducible exact h
    fors_leaves_4_spec := fun p raw4 base_ctr hctr => by
      have h := chains_strided_wp hCore p raw4 base_ctr 1#u32 1#u32
        (fun i hi => by
          have h4 : (4#usize).val = 4 := rfl
          have h1 : (1#u32).val = 1 := rfl
          rw [h1]; omega)
      refine Std.WP.spec_mono h fun out hout k hk => ?_
      simpa [chainIter16] using hout k hk
    wots_prf_64_spec := fun sk base_ctr hctr => by
      have h := Std.WP.spec_mono
        (prf_pairs_wp (M := 32#usize) (M2 := 64#usize) hCore sk base_ctr (by decide)
          (by have := usize_max_ge; have h32 : (32#usize).val = 32 := rfl; omega)
          (by have h32 : (32#usize).val = 32 := rfl; omega))
        (fun out hout (c : Nat) (hc : c < 64) => hout c hc)
      change (blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.wots_prf_64 sk base_ctr) ⦃ _ => _ ⦄
      unfold blincs.blincs_verify_kernels.servil.Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.wots_prf_64
      with_reducible exact h
    wots_chains_64_step1_spec := fun p cur base_ctr hctr => by
      have h := chains_strided_wp hCore p cur base_ctr 4#u32 1#u32
        (fun i hi => by
          have h64 : (64#usize).val = 64 := rfl
          have h4 : (4#u32).val = 4 := rfl
          have h1 : (1#u32).val = 1 := rfl
          rw [h4, h1]; omega)
      refine Std.WP.spec_mono h fun out hout c hc => ?_
      have h4 : (4#u32).val = 4 := rfl
      simpa [chainIter16, h4, Nat.mul_comm] using hout c hc
    wots_chains_64_step4_spec := fun p raw base_ctr hctr => by
      have h := chains_strided_wp hCore p raw base_ctr 4#u32 4#u32
        (fun i hi => by
          have h64 : (64#usize).val = 64 := rfl
          have h4 : (4#u32).val = 4 := rfl
          rw [h4]; omega)
      refine Std.WP.spec_mono h fun out hout c hc => ?_
      have h4 : (4#u32).val = 4 := rfl
      have hc' := hout c hc
      rw [h4, Nat.mul_comm c 4] at hc'
      simpa [chainIter16, Nat.add_assoc] using hc' }

private theorem servil_signer_stream_new_keyed_spec [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) (k : Array Std.U8 32#usize) :
    blincs.blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.new_keyed k ⦃ h =>
      hCore.verify.HasherSpec h (bytesToList k) [] ⦄ := by
  unfold blincs.blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.new_keyed
  have hi := hCore.verify.init_ok
  step with hi
  step with sign_hasher_new_keyed_wp hCore k none as ⟨h, hh⟩
  exact hh

private theorem servil_signer_stream_update_spec [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) (key bs : List UInt8)
    (h : blincs.blincs_verify_kernels.servil.ServilStreamHasher) (inp : Slice Std.U8)
    (hinv : hCore.verify.HasherSpec h key bs) (hlen : bs.length + inp.val.length ≤ 1024 * (2 ^ 54 - 1)) :
    blincs.blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.update h inp ⦃ h1 =>
      hCore.verify.HasherSpec h1 key (bs ++ sliceToList inp) ⦄ := by
  unfold blincs.blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.update
  step with hCore.verify.hasher_update_keyed key bs h inp hinv (by omega) as ⟨h1, back, hh1⟩
  exact hh1

private theorem servil_signer_stream_finalize_spec [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) (key bs : List UInt8)
    (h : blincs.blincs_verify_kernels.servil.ServilStreamHasher)
    (hinv : hCore.verify.HasherSpec h key bs) :
    blincs.blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.finalize h ⦃ out =>
      bytesToList out = blake3Keyed key bs ⦄ := by
  unfold blincs.blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.finalize
  step with hCore.verify.hasher_finalize_keyed key bs h hinv as ⟨dh, hdh⟩
  exact hCore.verify.hash_as_bytes_spec dh _ hdh (blake3Keyed_length _ _)

/-- **Signer Streaming Adapter Seam-Closure Theorem:** For EVERY `Blake3CoreSignHost`
    satisfying `Blake3CoreSignSound`, the LIVE-EXTRACTED `crates/blincs-verify-kernels/src/servil.rs`
    `ServilStreamHasher` (`new_keyed`, `update`, `finalize`) in `BlincsSigner` provably
    satisfies `SignerStreamHasherSound` — closing the signer-side streaming seam completely. -/
def rust_servil_signer_stream_hasher_sound [host : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound) :
    SignerStreamHasherSound blincs.blincs_verify_kernels.servil.ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher :=
  { Inv := fun key bs h => hCore.verify.HasherSpec h key bs
    new_keyed_spec := servil_signer_stream_new_keyed_spec hCore
    update_spec := servil_signer_stream_update_spec hCore
    finalize_spec := servil_signer_stream_finalize_spec hCore }

end BlincsServilSignerProof
