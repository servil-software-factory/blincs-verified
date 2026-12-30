/-
  QuorumAndBatchProof.lean — End-to-end Lean 4.36.0 formal verification of BLINCS consensus
  threshold arithmetic, all-valid batch verification, and weighted-threshold quorum verification:
    - `quorum.Threshold.{required_weight, meets, can_reach}` (overflow-free across `0..=u128::MAX`)
    - `quorum.verify_batch_flat_with` / `quorum.verify_batch_flat`
    - `quorum.verify_quorum_flat_with` / `quorum.verify_quorum_flat` (uniform first-encounter
      deduplication, upfront prescreening, exact `u128` weight tally, and dual-direction
      short-circuiting soundness + completeness!)

  Strictly `[propext, Classical.choice, Quot.sound]` — zero custom axioms.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec
import BackendContract
import ShapeAndTweaksProof
import EndToEndFlagshipProof
import ServilVerifyProof

open Aeneas Aeneas.Std Result
open blincs_verify
open BlincsFlagshipProof
open BlincsShapeProof
open BlincsEndToEndProof

set_option linter.concreteInstances false

namespace BlincsQuorumProof

-- ========================================================================== --
-- 1. Pure Unbounded-Nat Threshold & Quorum Specifications                    --
-- ========================================================================== --

/-- Exact unbounded-`Nat` weighted threshold condition (zero overflow, fail-closed). -/
def thresholdMeetsMath (t : quorum.Threshold) (valid total : Nat) : Prop :=
  match t with
  | .StrictTwoThirds => 0 < total ∧ 3 * valid > 2 * total
  | .AtLeastTwoThirds => 0 < total ∧ 3 * valid ≥ 2 * total
  | .StrictMajority => 0 < total ∧ 2 * valid > total
  | .AtLeast req => 0 < total ∧ 0 < req.val ∧ req.val ≤ total ∧ valid ≥ req.val

theorem thresholdMeetsMath_mono {t : quorum.Threshold} {v1 v2 total : Nat}
    (hle : v1 ≤ v2) (h : thresholdMeetsMath t v1 total) : thresholdMeetsMath t v2 total := by
  cases t with
  | StrictTwoThirds => unfold thresholdMeetsMath at h ⊢; omega
  | AtLeastTwoThirds => unfold thresholdMeetsMath at h ⊢; omega
  | StrictMajority => unfold thresholdMeetsMath at h ⊢; omega
  | AtLeast req => unfold thresholdMeetsMath at h ⊢; omega

-- ========================================================================== --
-- 2. Overflow-Free `u128` Threshold Proofs (`required_weight`, `meets`)      --
-- ========================================================================== --

private theorem u128_max_eq : U128.max = 2 ^ 128 - 1 := by
  simp [U128.max, U128.numBits]

@[step]
theorem rust_threshold_required_weight_spec (t : quorum.Threshold) (total : Std.U128) :
    quorum.Threshold.required_weight t total ⦃ o =>
      match o with
      | none => ∀ v : Nat, ¬ thresholdMeetsMath t v total.val
      | some req =>
        req.val ≤ total.val ∧
        ∀ v : Nat, v ≥ req.val ↔ thresholdMeetsMath t v total.val ⦄ := by
  unfold quorum.Threshold.required_weight
  have hmax : total.val ≤ U128.max := by
    have hb := total.hBounds
    have hm : U128.max = 2 ^ 128 - 1 := u128_max_eq
    have hnb : UScalarTy.U128.numBits = 128 := rfl
    rw [hnb] at hb; omega
  have hmax_eq := u128_max_eq
  by_cases hz : total = 0#u128
  · simp only [hz, ↓reduceIte]; apply wp_ok
    have h0v : (0#u128).val = 0 := rfl
    have ht0 : total.val = 0 := (congrArg UScalar.val hz).trans h0v
    intro v h; cases t <;> unfold thresholdMeetsMath at h <;> omega
  · simp only [hz, ↓reduceIte]
    have ht_pos : 0 < total.val := by
      have : total.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq h0)
      omega
    cases t with
    | StrictTwoThirds =>
      step as ⟨q, hq⟩
      step as ⟨r, hr⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, fun v => ?_⟩
      unfold thresholdMeetsMath; omega
    | AtLeastTwoThirds =>
      step as ⟨q, hq⟩
      step as ⟨r, hr⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, fun v => ?_⟩
      unfold thresholdMeetsMath; omega
    | StrictMajority =>
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun v => ?_⟩
      unfold thresholdMeetsMath; omega
    | AtLeast req =>
      by_cases hr0 : req = 0#u128
      · simp only [hr0, ↓reduceIte]; apply wp_ok
        have h0v : (0#u128).val = 0 := rfl
        have hreq0 : req.val = 0 := (congrArg UScalar.val hr0).trans h0v
        intro v h; unfold thresholdMeetsMath at h; omega
      · simp only [hr0, ↓reduceIte]
        have hreq_pos : 0 < req.val := by
          have : req.val ≠ 0 := fun h0 => hr0 (UScalar.eq_of_val_eq h0); omega
        by_cases hgt : req > total
        · simp only [hgt, ↓reduceIte]; apply wp_ok
          have hrgt : total.val < req.val := hgt
          intro v h; unfold thresholdMeetsMath at h; omega
        · simp only [hgt, ↓reduceIte]; apply wp_ok
          have hrle : req.val ≤ total.val := by have : ¬ (total.val < req.val) := hgt; omega
          refine ⟨hrle, fun v => ?_⟩
          unfold thresholdMeetsMath; omega

@[step]
theorem rust_threshold_meets_iff_math (t : quorum.Threshold) (valid total : Std.U128) :
    quorum.Threshold.meets t valid total ⦃ b => b = true ↔ thresholdMeetsMath t valid.val total.val ⦄ := by
  unfold quorum.Threshold.meets
  step with rust_threshold_required_weight_spec t total as ⟨o, ho⟩
  cases o with
  | none =>
    simp only []; apply wp_ok
    exact Iff.intro (fun h => by cases h) (fun hm => absurd hm (ho valid.val))
  | some req =>
    simp only []; apply wp_ok
    obtain ⟨_, hiff⟩ := ho
    have hge : decide (valid >= req) = true ↔ valid.val ≥ req.val := by
      simp [ge_iff_le]
    exact hge.trans (hiff valid.val)

@[step]
theorem rust_threshold_can_reach_iff_math (t : quorum.Threshold) (maxp total : Std.U128) :
    quorum.Threshold.can_reach t maxp total ⦃ b => b = true ↔ thresholdMeetsMath t maxp.val total.val ⦄ :=
  rust_threshold_meets_iff_math t maxp total

-- ========================================================================== --
-- 3. Flat Slice Extraction & All-Valid Batch Verification                    --
-- ========================================================================== --

def flatSigBytes (blob : List UInt8) (off len : Nat) : List UInt8 :=
  (blob.drop off).take len

@[step]
theorem rust_flat_sig_slice_spec (blob : Slice Std.U8) (off len : Std.Usize) :
    quorum.flat_sig_slice blob off len ⦃ o =>
      match o with
      | none => ¬ (off.val ≤ blob.val.length ∧ len.val ≤ blob.val.length - off.val)
      | some s =>
        off.val ≤ blob.val.length ∧ len.val ≤ blob.val.length - off.val ∧
        sliceToList s = flatSigBytes (sliceToList blob) off.val len.val ⦄ := by
  unfold quorum.flat_sig_slice
  have hlen : (Slice.len blob).val = blob.val.length := rfl
  by_cases h1 : off > Slice.len blob
  · simp only [h1, ↓reduceIte]; apply wp_ok
    have : blob.val.length < off.val := h1; omega
  · simp only [h1, ↓reduceIte]
    have hoff : off.val ≤ blob.val.length := by have : ¬ (blob.val.length < off.val) := h1; omega
    step as ⟨rem, hrem⟩
    by_cases h2 : len > rem
    · simp only [h2, ↓reduceIte]; apply wp_ok
      have : rem.val < len.val := h2; omega
    · simp only [h2, ↓reduceIte]
      have hlen_le : len.val ≤ blob.val.length - off.val := by have : ¬ (rem.val < len.val) := h2; omega
      have hmax_b : blob.val.length ≤ Usize.max := blob.property
      step as ⟨end_off, hend⟩
      step as ⟨s, hs⟩
      refine ⟨hoff, hlen_le, ?_⟩
      unfold flatSigBytes
      have hslen : s.val.length = len.val := by rw [hs]; simp [List.slice]; omega
      apply List.ext_getElem
      · simp [sliceToList, hslen]; omega
      · intro k hk1 hk2
        simp only [sliceToList, List.getElem_map, List.getElem_take, List.getElem_drop]
        have hk_lt : k < len.val := by rw [sliceToList_length] at hk1; omega
        have hopt := congrArg (fun l => l[k]?) hs
        rw [List.getElem?_eq_getElem (by omega : k < s.val.length)] at hopt
        simp only [List.slice] at hopt
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            List.getElem?_eq_getElem (by omega)] at hopt
        rw [Option.some.inj hopt]

@[step]
theorem rust_verify_one_flat_iff_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (vk : Array Std.U8 24#usize)
    (ctx msg blob : Slice Std.U8) (off len : Std.Usize)
    (hctx : ctx.val.length ≤ 255) (htot : 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    quorum.verify_one_flat B vk ctx msg blob off len ⦃ ok =>
      ok = true ↔
        off.val ≤ blob.val.length ∧ len.val ≤ blob.val.length - off.val ∧
        BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList msg)
          (flatSigBytes (sliceToList blob) off.val len.val) = true ⦄ := by
  unfold quorum.verify_one_flat
  have hblen : (Slice.len blob).val = blob.val.length := rfl
  by_cases h1 : off > Slice.len blob
  · simp only [h1, ↓reduceIte]; apply wp_ok
    have : blob.val.length < off.val := h1
    exact Iff.intro (fun h => by cases h) (fun h => by omega)
  · simp only [h1, ↓reduceIte]
    have hoff : off.val ≤ blob.val.length := by have : ¬ (blob.val.length < off.val) := h1; omega
    step as ⟨rem, hrem⟩
    by_cases h2 : len > rem
    · simp only [h2, ↓reduceIte]; apply wp_ok
      have : rem.val < len.val := h2
      exact Iff.intro (fun h => by cases h) (fun h => by omega)
    · simp only [h2, ↓reduceIte]
      have hlen_le : len.val ≤ blob.val.length - off.val := by have : ¬ (rem.val < len.val) := h2; omega
      have hmax_b : blob.val.length ≤ Usize.max := blob.property
      step as ⟨end_off, hend⟩
      step as ⟨sig, hsig⟩
      have hsig_eq : sliceToList sig = flatSigBytes (sliceToList blob) off.val len.val := by
        unfold flatSigBytes
        have hslen : sig.val.length = len.val := by rw [hsig]; simp [List.slice]; omega
        apply List.ext_getElem
        · simp [sliceToList, hslen]; omega
        · intro k hk1 hk2
          simp only [sliceToList, List.getElem_map, List.getElem_take, List.getElem_drop]
          have hk_lt : k < len.val := by rw [sliceToList_length] at hk1; omega
          have hopt := congrArg (fun l => l[k]?) hsig
          rw [List.getElem?_eq_getElem (by omega : k < sig.val.length)] at hopt
          simp only [List.slice] at hopt
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              List.getElem?_eq_getElem (by omega)] at hopt
          rw [Option.some.inj hopt]
      step with rust_parse_and_validate_header_spec sig as ⟨ohdr, hohdr⟩
      cases ohdr with
      | none =>
        simp only []; apply wp_ok
        refine Iff.intro (fun h => by cases h) (fun ⟨_, _, hv⟩ => ?_)
        rw [← hsig_eq] at hv
        unfold BlincsSpec.verifySpec at hv
        simp only [show ¬ ((sliceToList ctx).length > 255) by rw [sliceToList_length]; omega, ↓reduceIte, hohdr] at hv
        cases hv
      | some hdr =>
        simp only []
        obtain ⟨hvalid, hsig_len, hparse_some⟩ := hohdr
        step with rust_verify_parsed_with_spec B hB vk hdr ctx msg sig hvalid hsig_len hctx htot as ⟨ok, hok⟩
        rw [← hsig_eq]
        have hv_eq : BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList msg) (sliceToList sig) = ok := by
          unfold BlincsSpec.verifySpec
          simp only [show ¬ ((sliceToList ctx).length > 255) by rw [sliceToList_length]; omega, ↓reduceIte, hparse_some]
          exact hok.symm
        rw [hv_eq]
        exact Iff.intro (fun h => ⟨hoff, hlen_le, h⟩) (fun ⟨_, _, h⟩ => h)

/-- End-to-end all-valid batch verification equivalence for ANY `B` satisfying `VerifyBackendSound B`. -/
theorem rust_verify_batch_flat_with_iff_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (keys : Slice VerifyingKey)
    (offs lens : Slice Std.Usize) (blob ctx msg : Slice Std.U8)
    (htot : ctx.val.length ≤ 255 → 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    quorum.verify_batch_flat_with B keys offs lens blob ctx msg ⦃ ok =>
      ok = true ↔
        ∃ (_hl1 : keys.val.length = offs.val.length) (_hl2 : keys.val.length = lens.val.length),
          ctx.val.length ≤ 255 ∧
          ∀ i (hi : i < keys.val.length),
            (offs.val[i]'(by omega)).val ≤ blob.val.length ∧
            (lens.val[i]'(by omega)).val ≤ blob.val.length - (offs.val[i]'(by omega)).val ∧
            BlincsSpec.verifySpec (bytesToList (keys.val[i]'hi)) (sliceToList ctx) (sliceToList msg)
              (flatSigBytes (sliceToList blob) (offs.val[i]'(by omega)).val (lens.val[i]'(by omega)).val) = true ⦄ := by
  unfold quorum.verify_batch_flat_with
  by_cases hne1 : (Slice.len keys != Slice.len offs) = true
  · simp only [hne1, ↓reduceIte]; apply wp_ok
    have hneq : keys.val.length ≠ offs.val.length := by
      intro heq
      have : Slice.len keys = Slice.len offs := UScalar.eq_of_val_eq heq
      simp [this] at hne1
    exact Iff.intro (fun h => by cases h) (fun ⟨h, _⟩ => absurd h hneq)
  · simp only [hne1, Bool.false_eq_true, ↓reduceIte]
    have hlen1 : keys.val.length = offs.val.length := by
      have : Slice.len keys = Slice.len offs := by by_contra h; exact hne1 (by simp [h])
      exact congrArg UScalar.val this
    by_cases hne2 : (Slice.len keys != Slice.len lens) = true
    · simp only [hne2, ↓reduceIte]; apply wp_ok
      have hneq : keys.val.length ≠ lens.val.length := by
        intro heq
        have : Slice.len keys = Slice.len lens := UScalar.eq_of_val_eq heq
        simp [this] at hne2
      exact Iff.intro (fun h => by cases h) (fun ⟨_, h, _⟩ => absurd h hneq)
    · simp only [hne2, Bool.false_eq_true, ↓reduceIte]
      have hlen2 : keys.val.length = lens.val.length := by
        have : Slice.len keys = Slice.len lens := by by_contra h; exact hne2 (by simp [h])
        exact congrArg UScalar.val this
      have hmax_ctx : shape.MAX_CTX_LEN.val = 255 := by unfold shape.MAX_CTX_LEN; rfl
      have hctx_len : (Slice.len ctx).val = ctx.val.length := rfl
      by_cases hctx_gt : Slice.len ctx > shape.MAX_CTX_LEN
      · simp only [hctx_gt, ↓reduceIte]; apply wp_ok
        have hgt : 255 < ctx.val.length := by have : shape.MAX_CTX_LEN.val < (Slice.len ctx).val := hctx_gt; omega
        exact Iff.intro (fun h => by cases h) (fun ⟨_, _, hc, _⟩ => by omega)
      · simp only [hctx_gt, ↓reduceIte]
        have hctx : ctx.val.length ≤ 255 := by have : ¬ (shape.MAX_CTX_LEN.val < (Slice.len ctx).val) := hctx_gt; omega
        have htot_ok := htot hctx
        unfold quorum.verify_batch_flat_with_loop
        apply loop.spec_decr_nat
          (inv := fun s =>
            ∃ (_hi : s.1.val ≤ keys.val.length),
              (s.2 = true → ∀ k (hk : k < s.1.val),
                (offs.val[k]'(by omega)).val ≤ blob.val.length ∧
                (lens.val[k]'(by omega)).val ≤ blob.val.length - (offs.val[k]'(by omega)).val ∧
                BlincsSpec.verifySpec (bytesToList (keys.val[k]'(by omega))) (sliceToList ctx) (sliceToList msg)
                  (flatSigBytes (sliceToList blob) (offs.val[k]'(by omega)).val (lens.val[k]'(by omega)).val) = true) ∧
              (s.2 = false → ¬ ∀ k (hk : k < keys.val.length),
                (offs.val[k]'(by omega)).val ≤ blob.val.length ∧
                (lens.val[k]'(by omega)).val ≤ blob.val.length - (offs.val[k]'(by omega)).val ∧
                BlincsSpec.verifySpec (bytesToList (keys.val[k]'hk)) (sliceToList ctx) (sliceToList msg)
                  (flatSigBytes (sliceToList blob) (offs.val[k]'(by omega)).val (lens.val[k]'(by omega)).val) = true))
          (measure := fun s => if s.2 then keys.val.length - s.1.val else 0)
        · intro ⟨i, all_ok⟩ ⟨hi, hgood, hbad⟩
          dsimp only at hi hgood hbad
          unfold quorum.verify_batch_flat_with_loop.body
          by_cases hlt : i < Slice.len keys
          · simp only [hlt, ↓reduceIte]; have hiv : i.val < keys.val.length := hlt
            by_cases ha : all_ok = true
            · subst ha; simp only [↓reduceIte]
              step as ⟨vk, hvk⟩
              have has : VerifyingKey.as_bytes vk ⦃ a => a = vk ⦄ := by unfold VerifyingKey.as_bytes; apply wp_ok; rfl
              step with has as ⟨vk1, hvk1⟩
              step as ⟨off, hoff⟩
              step as ⟨len, hlen⟩
              step with rust_verify_one_flat_iff_spec B hB vk1 ctx msg blob off len hctx htot_ok as ⟨b, hb⟩
              by_cases hbt : b = true
              · subst hbt; simp only [↓reduceIte]
                have hmax_k : keys.val.length ≤ Usize.max := keys.property
                step as ⟨i1, hi1⟩
                refine ⟨⟨by omega, ?_, ?_⟩, by simp; omega⟩
                · intro _ k hk
                  by_cases hki : k = i.val
                  · subst hki; rw [← hvk, ← hvk1, ← hoff, ← hlen]; exact hb.mp rfl
                  · exact hgood rfl k (by omega)
                · intro h; cases h
              · have hbf : b = false := by cases b <;> simp_all
                subst hbf; simp only [Bool.false_eq_true, ↓reduceIte]
                have hmax_k : keys.val.length ≤ Usize.max := keys.property
                step as ⟨i1, hi1⟩
                refine ⟨⟨by omega, ?_, ?_⟩, by simp; omega⟩
                · intro h; cases h
                · intro _ hall
                  have hi_ok := hall i.val hiv
                  rw [← hvk, ← hvk1, ← hoff, ← hlen] at hi_ok
                  have := hb.mpr hi_ok; cases this
            · have haf : all_ok = false := by cases all_ok <;> simp_all
              subst haf; simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok
              exact Iff.intro (fun h => by cases h) (fun ⟨_, _, _, hall⟩ => False.elim (hbad rfl hall))
          · simp only [hlt, ↓reduceIte]; apply wp_ok
            have hi_eq : i.val = keys.val.length := by have : ¬ (i.val < keys.val.length) := hlt; omega
            cases all_ok with
            | false => exact Iff.intro (fun h => by cases h) (fun ⟨_, _, _, hall⟩ => False.elim (hbad rfl hall))
            | true => exact Iff.intro (fun _ => ⟨hlen1, hlen2, hctx, fun k hk => hgood rfl k (by omega)⟩) (fun _ => rfl)
        · refine ⟨Nat.zero_le _, ?_, ?_⟩
          · intro _ k hk; exact absurd hk (Nat.not_lt_zero k)
          · intro h; cases h

theorem rust_verify_batch_flat_iff_spec [host : Blake3CoreVerifyHost]
    (hCore : BlincsServilVerifyProof.Blake3CoreVerifySound)
    (keys : Slice VerifyingKey)
    (offs lens : Slice Std.Usize) (blob ctx msg : Slice Std.U8)
    (htot : ctx.val.length ≤ 255 → 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    quorum.verify_batch_flat keys offs lens blob ctx msg ⦃ ok =>
      ok = true ↔
        ∃ (_hl1 : keys.val.length = offs.val.length) (_hl2 : keys.val.length = lens.val.length),
          ctx.val.length ≤ 255 ∧
          ∀ i (hi : i < keys.val.length),
            (offs.val[i]'(by omega)).val ≤ blob.val.length ∧
            (lens.val[i]'(by omega)).val ≤ blob.val.length - (offs.val[i]'(by omega)).val ∧
            BlincsSpec.verifySpec (bytesToList (keys.val[i]'hi)) (sliceToList ctx) (sliceToList msg)
              (flatSigBytes (sliceToList blob) (offs.val[i]'(by omega)).val (lens.val[i]'(by omega)).val) = true ⦄ :=
  rust_verify_batch_flat_with_iff_spec _
    (BlincsServilVerifyProof.rust_servil_verify_backend_sound hCore) keys offs lens blob ctx msg htot

-- ========================================================================== --
-- 4. Weighted-Threshold Quorum Specification & Helpers                       --
-- ========================================================================== --

/-- Total stake weight across all validator keys in unbounded `Nat`. -/
def quorumTotalWeight : List quorum.WeightedKey → Nat
  | [] => 0
  | k :: ks => k.weight.val + quorumTotalWeight ks

/-- Sum of weights of keys currently marked `true` in `seen` (proves boundedness without Finsets!). -/
def sumSeenWeight : List quorum.WeightedKey → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | k :: ks, b :: bs => (if b then k.weight.val else 0) + sumSeenWeight ks bs

private theorem quorumTotalWeight_append (xs ys : List quorum.WeightedKey) :
    quorumTotalWeight (xs ++ ys) = quorumTotalWeight xs + quorumTotalWeight ys := by
  induction xs with
  | nil => simp [quorumTotalWeight]
  | cons x xs ih => simp [quorumTotalWeight, ih, Nat.add_assoc]

private theorem quorumTotalWeight_le_mul (ks : List quorum.WeightedKey) :
    quorumTotalWeight ks ≤ ks.length * (2 ^ 64 - 1) := by
  induction ks with
  | nil => simp [quorumTotalWeight]
  | cons k ks ih =>
    have hk : k.weight.val < 2 ^ 64 := k.weight.bv.isLt
    simp only [quorumTotalWeight, List.length_cons]
    have hmul : (ks.length + 1) * (2 ^ 64 - 1) = ks.length * (2 ^ 64 - 1) + (2 ^ 64 - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem quorumTotalWeight_le_u128_max (keys : Slice quorum.WeightedKey) :
    quorumTotalWeight keys.val ≤ U128.max := by
  have hlen : keys.val.length ≤ Usize.max := keys.property
  have hub : Usize.max ≤ 2 ^ 64 - 1 := by
    have h := Usize.bounds_eq
    rcases h with h32 | h64
    · rw [h32]; simp [U32.max, U32.numBits]
    · rw [h64]; simp [U64.max, U64.numBits]
  have h1 := quorumTotalWeight_le_mul keys.val
  have h2 : keys.val.length * (2 ^ 64 - 1) ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul_right (2 ^ 64 - 1) (le_trans hlen hub)
  have h3 : (2 ^ 64 - 1) * (2 ^ 64 - 1) ≤ U128.max := by
    rw [u128_max_eq]; decide
  exact le_trans (le_trans h1 h2) h3

private theorem sumSeenWeight_le_total : ∀ (ks : List quorum.WeightedKey) (bs : List Bool),
    sumSeenWeight ks bs ≤ quorumTotalWeight ks
  | [], _ => Nat.le_refl 0
  | _ :: ks, [] => Nat.zero_le _
  | k :: ks, b :: bs => by
    have ih := sumSeenWeight_le_total ks bs
    cases b <;> simp only [sumSeenWeight, quorumTotalWeight, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem sumSeenWeight_all_false : ∀ (ks : List quorum.WeightedKey) (bs : List Bool),
    (∀ i (hi : i < bs.length), bs[i]'hi = false) → sumSeenWeight ks bs = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, b :: bs, hall => by
    have hb0 : b = false := hall 0 (by simp)
    have hrest : ∀ i (hi : i < bs.length), bs[i]'hi = false :=
      fun i hi => hall (i + 1) (by simp; omega)
    simp [sumSeenWeight, hb0, sumSeenWeight_all_false ks bs hrest]

private theorem sumSeenWeight_set_true : ∀ (ks : List quorum.WeightedKey) (bs : List Bool)
    (idx : Nat) (hk : idx < ks.length) (hb : idx < bs.length),
    bs[idx]'hb = false →
    sumSeenWeight ks (bs.set idx true) = sumSeenWeight ks bs + (ks[idx]'hk).weight.val
  | [], _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: _, [], _, _, hb, _ => absurd hb (Nat.not_lt_zero _)
  | k :: ks, b :: bs, 0, hk, hb, hf => by
    simp only [List.getElem_cons_zero] at hf
    simp [List.set, sumSeenWeight, hf, Nat.add_comm]
  | k :: ks, b :: bs, idx + 1, hk, hb, hf => by
    have ih := sumSeenWeight_set_true ks bs idx (by simp at hk; omega) (by simp at hb; omega) (by simpa using hf)
    simp only [List.set, sumSeenWeight, List.getElem_cons_succ, ih, Nat.add_assoc]

/-- Pure first-encounter predicate: entry `k` in `refs` is in-range and is the FIRST occurrence of
    its `signer_index` in `refs[0..k]` (uniform across malformed, zero-weight, and valid entries). -/
def isFirstEncounter (nKeys : Nat) (refs : List quorum.FlatSignatureRef) (k : Nat) : Prop :=
  ∃ (hk : k < refs.length),
    (refs[k]'hk).signer_index.val < nKeys ∧
    ∀ m (hm : m < k), (refs[m]'(by omega)).signer_index.val ≠ (refs[k]'hk).signer_index.val

/-- Whether entry `k` passes prescreening (first encounter, in-range, weight > 0, in-bounds slice, valid header). -/
def isCandAt (keys : List quorum.WeightedKey) (refs : List quorum.FlatSignatureRef)
    (blob : List UInt8) (k : Nat) : Prop :=
  ∃ (hfe : isFirstEncounter keys.length refs k),
    let r := refs[k]'hfe.1
    let idx := r.signer_index.val
    (keys[idx]'hfe.2.1).weight.val > 0 ∧
    r.sig_offset.val ≤ blob.length ∧
    r.sig_len.val ≤ blob.length - r.sig_offset.val ∧
    (BlincsSpec.parseHeaderSpec (flatSigBytes blob r.sig_offset.val r.sig_len.val)).isSome = true

/-- Whether entry `k` is a fully valid first-encounter quorum signature under `BlincsSpec.verifySpec`. -/
def isValidAt (keys : List quorum.WeightedKey) (refs : List quorum.FlatSignatureRef)
    (blob ctx msg : List UInt8) (k : Nat) : Prop :=
  ∃ (hfe : isFirstEncounter keys.length refs k),
    let r := refs[k]'hfe.1
    let idx := r.signer_index.val
    (keys[idx]'hfe.2.1).weight.val > 0 ∧
    r.sig_offset.val ≤ blob.length ∧
    r.sig_len.val ≤ blob.length - r.sig_offset.val ∧
    BlincsSpec.verifySpec (bytesToList (keys[idx]'hfe.2.1).key) ctx msg
      (flatSigBytes blob r.sig_offset.val r.sig_len.val) = true

private theorem isCandAt_of_isValidAt {keys refs blob ctx msg k}
    (h : isValidAt keys refs blob ctx msg k) : isCandAt keys refs blob k := by
  rcases h with ⟨hfe, hw, hoff, hlen, hv⟩
  refine ⟨hfe, hw, hoff, hlen, ?_⟩
  unfold BlincsSpec.verifySpec at hv
  split at hv
  · cases hv
  · cases hp : BlincsSpec.parseHeaderSpec (flatSigBytes blob (refs[k]'hfe.1).sig_offset.val (refs[k]'hfe.1).sig_len.val) with
    | none => rw [hp] at hv; cases hv
    | some _ => rfl

/-- Weight contributed at index `k` by a prescreened candidate (classical `Nat` value). -/
noncomputable def candWeightAt (keys : List quorum.WeightedKey) (refs : List quorum.FlatSignatureRef)
    (blob : List UInt8) (k : Nat) : Nat :=
  letI := Classical.propDecidable
  if h : isCandAt keys refs blob k then (keys[(refs[k]'h.1.1).signer_index.val]'h.1.2.1).weight.val else 0

/-- Count contribution (0 or 1) at index `k` for prescreened candidates. -/
noncomputable def candCountAt (keys : List quorum.WeightedKey) (refs : List quorum.FlatSignatureRef)
    (blob : List UInt8) (k : Nat) : Nat :=
  letI := Classical.propDecidable
  if isCandAt keys refs blob k then 1 else 0

/-- Weight contributed at index `k` by a fully valid first-encounter signer. -/
noncomputable def validWeightAt (keys : List quorum.WeightedKey) (refs : List quorum.FlatSignatureRef)
    (blob ctx msg : List UInt8) (k : Nat) : Nat :=
  letI := Classical.propDecidable
  if h : isValidAt keys refs blob ctx msg k then (keys[(refs[k]'h.1.1).signer_index.val]'h.1.2.1).weight.val else 0

private theorem validWeightAt_le_candWeightAt (keys refs blob ctx msg k) :
    validWeightAt keys refs blob ctx msg k ≤ candWeightAt keys refs blob k := by
  unfold validWeightAt candWeightAt
  let _ := Classical.propDecidable
  by_cases hv : isValidAt keys refs blob ctx msg k
  · have hc := isCandAt_of_isValidAt hv
    simp only [hv, hc, ↓reduceDIte]; exact Nat.le_refl _
  · simp only [hv, ↓reduceDIte]; exact Nat.zero_le _

/-- Prefix sum `∑_{k < n} f k`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Suffix sum `∑_{lo ≤ k < hi} f k`. -/
def sumSlice (f : Nat → Nat) (lo hi : Nat) : Nat :=
  sumRange f hi - sumRange f lo

private theorem sumRange_mono {f g : Nat → Nat} (hfg : ∀ k, f k ≤ g k) :
    ∀ n, sumRange f n ≤ sumRange g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sumRange_mono hfg n) (hfg n)

private theorem sumRange_le_of_le (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    sumRange f a ≤ sumRange f b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [sumRange]; omega

private theorem sumRange_split_le {f g : Nat → Nat} (hfg : ∀ k, f k ≤ g k) {j n : Nat} (hjn : j ≤ n) :
    sumRange f n - sumRange f j ≤ sumRange g n - sumRange g j := by
  induction hjn with
  | refl => simp
  | @step m hjm ih =>
    have h1 := sumRange_le_of_le f hjm
    have h2 := sumRange_le_of_le g hjm
    have h3 := hfg m
    simp only [sumRange]; omega

/-- Pure mathematical total valid quorum weight across all `refs`. -/
noncomputable def quorumValidWeight (keys : List quorum.WeightedKey) (refs : List quorum.FlatSignatureRef)
    (blob ctx msg : List UInt8) : Nat :=
  sumRange (validWeightAt keys refs blob ctx msg) refs.length

/-- Pure mathematical weighted-threshold quorum specification: valid context length and
    first-encounter valid weight meets the exact unbounded-`Nat` threshold. -/
def quorumSpec (keys : List quorum.WeightedKey) (refs : List quorum.FlatSignatureRef)
    (blob ctx msg : List UInt8) (threshold : quorum.Threshold) : Prop :=
  ctx.length ≤ 255 ∧
  thresholdMeetsMath threshold (quorumValidWeight keys refs blob ctx msg) (quorumTotalWeight keys)

@[step]
theorem rust_clear_seen_spec (seen : Slice Bool) :
    quorum.clear_seen seen ⦃ s =>
      s.val.length = seen.val.length ∧ ∀ i (hi : i < s.val.length), s.val[i]'hi = false ⦄ := by
  unfold quorum.clear_seen quorum.clear_seen_loop
  apply loop.spec_decr_nat
    (inv := fun st =>
      ∃ (_hl : st.1.val.length = seen.val.length) (_hi : st.2.val ≤ seen.val.length),
        ∀ k (hk : k < st.2.val), st.1.val[k]'(by omega) = false)
    (measure := fun st => seen.val.length - st.2.val)
  · intro ⟨s, i⟩ ⟨hlen, hi, hzero⟩
    dsimp only at hlen hi hzero
    unfold quorum.clear_seen_loop.body
    by_cases hlt : i < Slice.len s
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < s.val.length := hlt
      have hmax : s.val.length ≤ Usize.max := s.property
      step as ⟨s1, hs1⟩
      step as ⟨i1, hi1⟩
      have hs1_len : s1.val.length = seen.val.length := by rw [hs1]; simp [hlen]
      refine ⟨⟨hs1_len, by omega, ?_⟩, by omega⟩
      intro k hk
      subst hs1
      by_cases hkeq : k = i.val
      · subst hkeq; simp
      · simp only [Slice.set_val_eq]; rw [List.getElem_set_ne (by omega)]; exact hzero k (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hi_eq : i.val = seen.val.length := by have : ¬ (i.val < s.val.length) := hlt; omega
      exact ⟨hlen, fun k hk => hzero k (by omega)⟩
  · exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_sum_key_weights_spec (keys : Slice quorum.WeightedKey) :
    quorum.sum_key_weights keys ⦃ tw => tw.val = quorumTotalWeight keys.val ⦄ := by
  unfold quorum.sum_key_weights quorum.sum_key_weights_loop
  have htot_le : quorumTotalWeight keys.val ≤ U128.max := quorumTotalWeight_le_u128_max keys
  apply loop.spec_decr_nat
    (inv := fun st =>
      st.2.val ≤ keys.val.length ∧ st.1.val = quorumTotalWeight (keys.val.take st.2.val))
    (measure := fun st => keys.val.length - st.2.val)
  · intro ⟨tw, i⟩ ⟨hi, htw⟩
    dsimp only at hi htw
    unfold quorum.sum_key_weights_loop.body
    by_cases hlt : i < Slice.len keys
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < keys.val.length := hlt
      have hmax_k : keys.val.length ≤ Usize.max := keys.property
      step as ⟨wk, hwk⟩
      have hfrom : lift (core.convert.num.FromU128U64.from wk.weight) ⦃ w128 => w128.val = wk.weight.val ⦄ := by
        apply wp_ok; rfl
      step with hfrom as ⟨w128, hw128⟩
      have htake_succ : keys.val.take (i.val + 1) = keys.val.take i.val ++ [wk] := by
        rw [List.take_succ_eq_append_getElem hiv, hwk]
      have hsum_succ : quorumTotalWeight (keys.val.take (i.val + 1)) = tw.val + w128.val := by
        rw [htake_succ, quorumTotalWeight_append, htw, hw128]; simp [quorumTotalWeight]
      have hsum_le : tw.val + w128.val ≤ U128.max := by
        have hsplit : keys.val = keys.val.take (i.val + 1) ++ keys.val.drop (i.val + 1) := (List.take_append_drop _ _).symm
        have htot_eq : quorumTotalWeight keys.val =
            quorumTotalWeight (keys.val.take (i.val + 1)) + quorumTotalWeight (keys.val.drop (i.val + 1)) := by
          conv_lhs => rw [hsplit]
          exact quorumTotalWeight_append _ _
        omega
      step as ⟨tw1, htw1⟩
      step as ⟨i1, hi1⟩
      refine ⟨?_, ?_, ?_⟩
      · omega
      · rw [hi1, hsum_succ, htw1]
      · omega
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hi_eq : i.val = keys.val.length := by have : ¬ (i.val < keys.val.length) := hlt; omega
      rw [htw, hi_eq, List.take_length]
  · exact ⟨Nat.zero_le _, rfl⟩

/-- Helper: `seen` agrees with the exact first-encounter set over `refs[0..i)`. -/
def seenMatchesPrefix (nKeys : Nat) (refs : List quorum.FlatSignatureRef) (i : Nat) (seen : List Bool) : Prop :=
  ∃ (_hlen : seen.length = nKeys),
    ∀ idx (_hidx : idx < nKeys),
      seen[idx]'(by omega) = true ↔
        ∃ (m : Nat) (_hm : m < i) (hml : m < refs.length), (refs[m]'hml).signer_index.val = idx

private theorem seenMatchesPrefix_zero (nKeys : Nat) (refs : List quorum.FlatSignatureRef) (seen : List Bool)
    (hlen : seen.length = nKeys) (hall : ∀ idx (hidx : idx < seen.length), seen[idx]'hidx = false) :
    seenMatchesPrefix nKeys refs 0 seen := by
  refine ⟨hlen, fun idx hidx => ?_⟩
  have hf := hall idx (by omega)
  exact Iff.intro (fun h => by rw [hf] at h; cases h) (fun ⟨m, hm, _⟩ => absurd hm (Nat.not_lt_zero m))

private theorem seenMatchesPrefix_step_skip {nKeys refs i seen}
    (hs : seenMatchesPrefix nKeys refs i seen) (hi : i < refs.length)
    (hskip : ¬ ((refs[i]'hi).signer_index.val < nKeys) ∨
             ∃ (hlt : (refs[i]'hi).signer_index.val < nKeys), seen[(refs[i]'hi).signer_index.val]'(by rw [hs.1]; exact hlt) = true) :
    seenMatchesPrefix nKeys refs (i + 1) seen := by
  rcases hs with ⟨hlen, hiff⟩
  refine ⟨hlen, fun idx hidx => ?_⟩
  constructor
  · intro ht
    obtain ⟨m, hm, hml, hmeq⟩ := (hiff idx hidx).mp ht
    exact ⟨m, by omega, hml, hmeq⟩
  · rintro ⟨m, hm, hml, hmeq⟩
    by_cases hmi : m = i
    · subst hmi
      rcases hskip with hout | ⟨hlt, ht⟩
      · exact False.elim (hout (by omega))
      · subst hmeq; exact ht
    · exact (hiff idx hidx).mpr ⟨m, by omega, hml, hmeq⟩

private theorem seenMatchesPrefix_step_set {nKeys refs i seen}
    (hs : seenMatchesPrefix nKeys refs i seen) (hi : i < refs.length)
    (hin : (refs[i]'hi).signer_index.val < nKeys) :
    seenMatchesPrefix nKeys refs (i + 1) (seen.set (refs[i]'hi).signer_index.val true) := by
  rcases hs with ⟨hlen, hiff⟩
  refine ⟨by simp [hlen], fun idx hidx => ?_⟩
  by_cases heq : idx = (refs[i]'hi).signer_index.val
  · subst heq
    have hset : (seen.set (refs[i]'hi).signer_index.val true)[(refs[i]'hi).signer_index.val]'(by simp [hlen]; exact hin) = true := by
      simp
    exact Iff.intro (fun _ => ⟨i, by omega, hi, rfl⟩) (fun _ => hset)
  · rw [List.getElem_set_ne (by omega)]
    constructor
    · intro ht
      obtain ⟨m, hm, hml, hmeq⟩ := (hiff idx hidx).mp ht
      exact ⟨m, by omega, hml, hmeq⟩
    · rintro ⟨m, hm, hml, hmeq⟩
      by_cases hmi : m = i
      · subst hmi; exact False.elim (heq hmeq.symm)
      · exact (hiff idx hidx).mpr ⟨m, by omega, hml, hmeq⟩

private theorem isFirstEncounter_iff_unseen {nKeys refs i seen}
    (hs : seenMatchesPrefix nKeys refs i seen) (hi : i < refs.length) :
    isFirstEncounter nKeys refs i ↔
      ∃ (hin : (refs[i]'hi).signer_index.val < nKeys),
        seen[(refs[i]'hi).signer_index.val]'(by rw [hs.1]; exact hin) = false := by
  rcases hs with ⟨hlen, hiff⟩
  constructor
  · rintro ⟨_, hin, hprev⟩
    refine ⟨hin, ?_⟩
    cases hb : seen[(refs[i]'hi).signer_index.val]'(by omega) with
    | false => rfl
    | true =>
      obtain ⟨m, hm, _, hmeq⟩ := (hiff _ hin).mp hb
      exact False.elim (hprev m hm hmeq)
  · rintro ⟨hin, hf⟩
    refine ⟨hi, hin, fun m hm hmeq => ?_⟩
    have ht : seen[(refs[i]'hi).signer_index.val]'(by omega) = true :=
      (hiff _ hin).mpr ⟨m, hm, by omega, hmeq⟩
    rw [hf] at ht; cases ht

@[step]
theorem rust_prescreen_one_parts_spec (keys : Slice quorum.WeightedKey) (seen : Slice Bool)
    (signer_index : Std.Usize) (sig : Slice Std.U8) (hlen_eq : seen.val.length = keys.val.length) :
    quorum.prescreen_one_parts keys seen signer_index sig ⦃ res =>
      let (o, seen1) := res
      seen1.val.length = keys.val.length ∧
      (if hin : signer_index.val < keys.val.length then
         if seen.val[signer_index.val]'(by omega) then
           seen1 = seen ∧ o = none
         else
           seen1.val = seen.val.set signer_index.val true ∧
           match o with
           | none =>
             (keys.val[signer_index.val]'hin).weight.val = 0 ∨
             BlincsSpec.parseHeaderSpec (sliceToList sig) = none
           | some (w, vk, hdr) =>
             let wk := keys.val[signer_index.val]'hin
             w = wk.weight ∧ w.val > 0 ∧ vk = wk.key ∧
             ParsedHeaderValid hdr ∧
             sig.val.length = (shapeToSpec hdr.shape).sigLen ∧
             BlincsSpec.parseHeaderSpec (sliceToList sig) = some (parsedHeaderToSpec hdr)
       else
         seen1 = seen ∧ o = none) ⦄ := by
  unfold quorum.prescreen_one_parts
  by_cases hge : signer_index >= Slice.len keys
  · simp only [hge, ↓reduceIte]; apply wp_ok
    have hout : ¬ (signer_index.val < keys.val.length) := by have : keys.val.length ≤ signer_index.val := hge; omega
    simp [hout, hlen_eq]
  · simp only [hge, ↓reduceIte]
    have hin : signer_index.val < keys.val.length := by have : ¬ (keys.val.length ≤ signer_index.val) := hge; omega
    step as ⟨b, hb⟩
    by_cases hbt : b = true
    · subst hbt; simp only [↓reduceIte]; apply wp_ok
      simp [hin, ← hb, hlen_eq]
    · have hbf : b = false := by cases b <;> simp_all
      subst hbf; simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨_, back, _, hback⟩
      have hback_val : (back true).val = seen.val.set signer_index.val true := by
        rw [hback]; exact Slice.set_val_eq seen signer_index true
      step as ⟨entry, hentry⟩
      have h0u64 : (0#u64).val = 0 := rfl
      by_cases hw0 : entry.weight = 0#u64
      · simp only [hw0, ↓reduceIte]; apply wp_ok
        have hwv0 : (keys.val[signer_index.val]'hin).weight.val = 0 := by
          rw [← hentry, hw0]; rfl
        have hlen1 : (back true).val.length = keys.val.length := by rw [hback_val]; simp [hlen_eq]
        refine ⟨hlen1, ?_⟩
        simp only [hin, ↓reduceDIte, ← hb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hback_val, Or.inl hwv0⟩
      · simp only [hw0, ↓reduceIte]
        have hw_pos : entry.weight.val > 0 := by
          have : entry.weight.val ≠ 0 := fun h0 => hw0 (UScalar.eq_of_val_eq h0)
          omega
        step with rust_parse_and_validate_header_spec sig as ⟨ohdr, hohdr⟩
        cases ohdr with
        | none =>
          simp only []; apply wp_ok
          have hlen1 : (back true).val.length = keys.val.length := by rw [hback_val]; simp [hlen_eq]
          refine ⟨hlen1, ?_⟩
          simp only [hin, ↓reduceDIte, ← hb, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hback_val, Or.inr hohdr⟩
        | some hdr =>
          simp only []
          have has : VerifyingKey.as_bytes entry.key ⦃ a => a = entry.key ⦄ := by
            unfold VerifyingKey.as_bytes; apply wp_ok; rfl
          step with has as ⟨vk, hvk⟩
          have hlen1 : (back true).val.length = keys.val.length := by rw [hback_val]; simp [hlen_eq]
          refine ⟨hlen1, ?_⟩
          simp only [hin, ↓reduceDIte, ← hb, Bool.false_eq_true, ↓reduceIte]
          rcases hohdr with ⟨hv, hsl, hps⟩
          exact ⟨hback_val, by rw [← hentry], by omega, by rw [hvk, ← hentry], hv, hsl, hps⟩

private theorem candWeightAt_eq_zero {keys refs blob k} (h : ¬ isCandAt keys refs blob k) :
    candWeightAt keys refs blob k = 0 := by
  unfold candWeightAt; let _ := Classical.propDecidable; simp [h]

private theorem candCountAt_eq_zero {keys refs blob k} (h : ¬ isCandAt keys refs blob k) :
    candCountAt keys refs blob k = 0 := by
  unfold candCountAt; let _ := Classical.propDecidable; simp [h]

private theorem candWeightAt_eq_weight {keys refs blob k} (h : isCandAt keys refs blob k) :
    candWeightAt keys refs blob k = (keys[(refs[k]'h.1.1).signer_index.val]'h.1.2.1).weight.val := by
  unfold candWeightAt; let _ := Classical.propDecidable; simp [h]

private theorem candCountAt_eq_one {keys refs blob k} (h : isCandAt keys refs blob k) :
    candCountAt keys refs blob k = 1 := by
  unfold candCountAt; let _ := Classical.propDecidable; simp [h]

private theorem validWeightAt_eq_zero {keys refs blob ctx msg k}
    (h : ¬ isValidAt keys refs blob ctx msg k) :
    validWeightAt keys refs blob ctx msg k = 0 := by
  unfold validWeightAt; let _ := Classical.propDecidable; simp [h]

private theorem validWeightAt_eq_weight {keys refs blob ctx msg k}
    (h : isValidAt keys refs blob ctx msg k) :
    validWeightAt keys refs blob ctx msg k = (keys[(refs[k]'h.1.1).signer_index.val]'h.1.2.1).weight.val := by
  unfold validWeightAt; let _ := Classical.propDecidable; simp [h]

@[step]
theorem rust_prescreen_pass_flat_spec (keys : Slice quorum.WeightedKey)
    (refs : Slice quorum.FlatSignatureRef) (blob : Slice Std.U8) (seen : Slice Bool)
    (hseen_len : seen.val.length = keys.val.length)
    (hseen_zero : ∀ idx (hidx : idx < seen.val.length), seen.val[idx]'hidx = false) :
    quorum.prescreen_pass_flat keys refs blob seen ⦃ res =>
      let ((rem_w, vc, rp), seen1) := res
      seen1.val.length = keys.val.length ∧
      rem_w.val = sumRange (candWeightAt keys.val refs.val (sliceToList blob)) refs.val.length ∧
      rem_w.val ≤ quorumTotalWeight keys.val ∧
      vc.val = sumRange (candCountAt keys.val refs.val (sliceToList blob)) refs.val.length ∧
      vc.val + rp.val = refs.val.length ⦄ := by
  unfold quorum.prescreen_pass_flat
  have htot_le : quorumTotalWeight keys.val ≤ U128.max := quorumTotalWeight_le_u128_max keys
  have hmax_r : refs.val.length ≤ Usize.max := refs.property
  have hloop :
      quorum.prescreen_pass_flat_loop keys refs blob seen 0#u128 0#usize 0#usize 0#usize ⦃ res =>
        let (seen1, rem_w, vc, rp) := res
        seen1.val.length = keys.val.length ∧
        rem_w.val = sumRange (candWeightAt keys.val refs.val (sliceToList blob)) refs.val.length ∧
        rem_w.val ≤ quorumTotalWeight keys.val ∧
        vc.val = sumRange (candCountAt keys.val refs.val (sliceToList blob)) refs.val.length ∧
        vc.val + rp.val = refs.val.length ⦄ := by
    unfold quorum.prescreen_pass_flat_loop
    apply loop.spec_decr_nat
      (inv := fun st =>
        let (s, rem_w, vc, rp, i) := st
        i.val ≤ refs.val.length ∧
        seenMatchesPrefix keys.val.length refs.val i.val s.val ∧
        rem_w.val = sumRange (candWeightAt keys.val refs.val (sliceToList blob)) i.val ∧
        rem_w.val ≤ sumSeenWeight keys.val s.val ∧
        vc.val = sumRange (candCountAt keys.val refs.val (sliceToList blob)) i.val ∧
        vc.val + rp.val = i.val)
      (measure := fun st => refs.val.length - st.2.2.2.2.val)
    · intro ⟨s, rem_w, vc, rp, i⟩ ⟨hi, hseen, hrem, hrem_le, hvc, hcnt⟩
      unfold quorum.prescreen_pass_flat_loop.body
      by_cases hlt : i < Slice.len refs
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < refs.val.length := hlt
        step as ⟨item, hitem⟩
        subst hitem
        step with rust_flat_sig_slice_spec blob (refs.val[i.val]'hiv).sig_offset (refs.val[i.val]'hiv).sig_len as ⟨osig, hosig⟩
        cases osig with
        | none =>
          simp only []
          have hnot_cand : ¬ isCandAt keys.val refs.val (sliceToList blob) i.val := by
            rintro ⟨_, _, hoff, hlen, _⟩
            rw [sliceToList_length] at hoff hlen
            exact hosig ⟨hoff, hlen⟩
          have hcw0 := candWeightAt_eq_zero hnot_cand
          have hcc0 := candCountAt_eq_zero hnot_cand
          by_cases hin : (refs.val[i.val]'hiv).signer_index < Slice.len keys
          · simp only [hin, ↓reduceIte]; have hinv : (refs.val[i.val]'hiv).signer_index.val < keys.val.length := hin
            have hslen : s.val.length = keys.val.length := hseen.1
            step as ⟨b, hb⟩
            by_cases hbt : b = true
            · subst hbt; simp only [↓reduceIte]
              step as ⟨rp1, hrp1⟩
              step as ⟨i1, hi1⟩
              refine ⟨by omega, ?_, ?_, hrem_le, ?_, by omega, by omega⟩
              · rw [hi1]; exact seenMatchesPrefix_step_skip hseen hiv (Or.inr ⟨hinv, by rw [← hb]⟩)
              · rw [hi1]; simp only [sumRange, hcw0]; omega
              · rw [hi1]; simp only [sumRange, hcc0]; omega
            · have hbf : b = false := by cases b <;> simp_all
              subst hbf; simp only [Bool.false_eq_true, ↓reduceIte]
              step as ⟨s1, hs1⟩
              step as ⟨rp1, hrp1⟩
              step as ⟨i1, hi1⟩
              have hss_eq : sumSeenWeight keys.val s1.val =
                  sumSeenWeight keys.val s.val + (keys.val[(refs.val[i.val]'hiv).signer_index.val]'hinv).weight.val := by
                rw [hs1, Slice.set_val_eq]; exact sumSeenWeight_set_true keys.val s.val _ hinv (by omega) (by rw [← hb])
              refine ⟨by omega, ?_, ?_, by omega, ?_, by omega, by omega⟩
              · rw [hi1, hs1, Slice.set_val_eq]; exact seenMatchesPrefix_step_set hseen hiv hinv
              · rw [hi1]; simp only [sumRange, hcw0]; omega
              · rw [hi1]; simp only [sumRange, hcc0]; omega
          · simp only [hin, ↓reduceIte]
            have hout : ¬ ((refs.val[i.val]'hiv).signer_index.val < keys.val.length) := hin
            step as ⟨rp1, hrp1⟩
            step as ⟨i1, hi1⟩
            refine ⟨by omega, ?_, ?_, hrem_le, ?_, by omega, by omega⟩
            · rw [hi1]; exact seenMatchesPrefix_step_skip hseen hiv (Or.inl hout)
            · rw [hi1]; simp only [sumRange, hcw0]; omega
            · rw [hi1]; simp only [sumRange, hcc0]; omega
        | some sig =>
          simp only []
          obtain ⟨hoff, hlen_le, hsig_eq⟩ := hosig
          step with rust_prescreen_one_parts_spec keys s (refs.val[i.val]'hiv).signer_index sig hseen.1 as ⟨o1, s1, hs1_all⟩
          rcases hs1_all with ⟨hs1_len, hs1_spec⟩
          split at hs1_spec
          · rename_i hin
            split at hs1_spec
            · rename_i hseen_b
              rcases hs1_spec with ⟨rfl, rfl⟩
              step as ⟨rp1, hrp1⟩
              step as ⟨i1, hi1⟩
              have hnot_fe : ¬ isFirstEncounter keys.val.length refs.val i.val := by
                rw [isFirstEncounter_iff_unseen hseen hiv]
                rintro ⟨_, hf⟩; exact Bool.false_ne_true (hf.symm.trans hseen_b)
              have hnot_cand : ¬ isCandAt keys.val refs.val (sliceToList blob) i.val := fun h => hnot_fe h.1
              refine ⟨by omega, ?_, ?_, hrem_le, ?_, by omega, by omega⟩
              · rw [hi1]; exact seenMatchesPrefix_step_skip hseen hiv (Or.inr ⟨hin, hseen_b⟩)
              · rw [hi1]; simp only [sumRange, candWeightAt_eq_zero hnot_cand]; omega
              · rw [hi1]; simp only [sumRange, candCountAt_eq_zero hnot_cand]; omega
            · rename_i hseen_nb
              have hseen_f : s.val[(refs.val[i.val]'hiv).signer_index.val]'(by have := hseen.1; omega) = false :=
                Bool.eq_false_iff.mpr hseen_nb
              rcases hs1_spec with ⟨hs1_val, ho1⟩
              have hfe : isFirstEncounter keys.val.length refs.val i.val :=
                (isFirstEncounter_iff_unseen hseen hiv).mpr ⟨hin, hseen_f⟩
              have hss_eq : sumSeenWeight keys.val s1.val =
                  sumSeenWeight keys.val s.val + (keys.val[(refs.val[i.val]'hiv).signer_index.val]'hin).weight.val := by
                rw [hs1_val]; exact sumSeenWeight_set_true keys.val s.val _ hin (by have := hseen.1; omega) hseen_f
              have hseen1 : seenMatchesPrefix keys.val.length refs.val (i.val + 1) s1.val := by
                rw [hs1_val]; exact seenMatchesPrefix_step_set hseen hiv hin
              cases o1 with
              | none =>
                simp only []
                step as ⟨rp1, hrp1⟩
                step as ⟨i1, hi1⟩
                have hnot_cand : ¬ isCandAt keys.val refs.val (sliceToList blob) i.val := by
                  rintro ⟨_, hw, _, _, hps⟩
                  rcases ho1 with hw0 | hpnone
                  · omega
                  · have hps' : (BlincsSpec.parseHeaderSpec (sliceToList sig)).isSome = true := hsig_eq ▸ hps
                    rw [hpnone] at hps'; cases hps'
                refine ⟨by omega, by rw [hi1]; exact hseen1, ?_, by omega, ?_, by omega, by omega⟩
                · rw [hi1]; simp only [sumRange, candWeightAt_eq_zero hnot_cand]; omega
                · rw [hi1]; simp only [sumRange, candCountAt_eq_zero hnot_cand]; omega
              | some t =>
                rcases t with ⟨weight, vk, hdr⟩
                rcases ho1 with ⟨hw_eq, hw_pos, _, _, _, hparse_some⟩
                simp only []
                have hfrom : lift (core.convert.num.FromU128U64.from weight) ⦃ w128 => w128.val = weight.val ⦄ := by
                  apply wp_ok; rfl
                step with hfrom as ⟨w128, hw128⟩
                have hwv : weight.val = (keys.val[(refs.val[i.val]'hiv).signer_index.val]'hin).weight.val :=
                  congrArg UScalar.val hw_eq
                have hrem_add_le : rem_w.val + w128.val ≤ U128.max := by
                  have h1 := sumSeenWeight_le_total keys.val s1.val
                  omega
                step as ⟨rem1, hrem1⟩
                step as ⟨vc1, hvc1⟩
                step as ⟨i1, hi1⟩
                have hcand : isCandAt keys.val refs.val (sliceToList blob) i.val := by
                  refine ⟨hfe, by omega, by rw [sliceToList_length]; exact hoff, by rw [sliceToList_length]; exact hlen_le, ?_⟩
                  have hps' : (BlincsSpec.parseHeaderSpec (sliceToList sig)).isSome = true := by rw [hparse_some]; rfl
                  exact hsig_eq ▸ hps'
                have hcw := candWeightAt_eq_weight hcand
                have hcc := candCountAt_eq_one hcand
                refine ⟨by omega, by rw [hi1]; exact hseen1, ?_, by omega, ?_, by omega, by omega⟩
                · rw [hi1]; simp only [sumRange, hcw]; omega
                · rw [hi1]; simp only [sumRange, hcc]; omega
          · rename_i hin
            rcases hs1_spec with ⟨rfl, rfl⟩
            step as ⟨rp1, hrp1⟩
            step as ⟨i1, hi1⟩
            have hnot_cand : ¬ isCandAt keys.val refs.val (sliceToList blob) i.val := by
              rintro ⟨hfe, _⟩; exact hin hfe.2.1
            refine ⟨by omega, ?_, ?_, hrem_le, ?_, by omega, by omega⟩
            · rw [hi1]; exact seenMatchesPrefix_step_skip hseen hiv (Or.inl hin)
            · rw [hi1]; simp only [sumRange, candWeightAt_eq_zero hnot_cand]; omega
            · rw [hi1]; simp only [sumRange, candCountAt_eq_zero hnot_cand]; omega
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hi_eq : i.val = refs.val.length := by have : ¬ (i.val < refs.val.length) := hlt; omega
        rw [hi_eq] at hrem hvc hcnt
        exact ⟨hseen.1, hrem, le_trans hrem_le (sumSeenWeight_le_total keys.val s.val), hvc, hcnt⟩
    · refine ⟨Nat.zero_le _, seenMatchesPrefix_zero keys.val.length refs.val seen.val hseen_len hseen_zero, rfl, Nat.zero_le _, rfl, rfl⟩
  step with hloop as ⟨s1, rem_w, vc, rp, hres⟩
  exact hres

private theorem quorumValidWeight_sandwich (keys : List quorum.WeightedKey)
    (refs : List quorum.FlatSignatureRef) (blob ctx msg : List UInt8)
    {j : Nat} (hj : j ≤ refs.length) :
    sumRange (validWeightAt keys refs blob ctx msg) j ≤ quorumValidWeight keys refs blob ctx msg ∧
    quorumValidWeight keys refs blob ctx msg ≤
      sumRange (validWeightAt keys refs blob ctx msg) j +
      (sumRange (candWeightAt keys refs blob) refs.length - sumRange (candWeightAt keys refs blob) j) := by
  unfold quorumValidWeight
  have hle1 := sumRange_le_of_le (validWeightAt keys refs blob ctx msg) hj
  have hle2 := sumRange_split_le (validWeightAt_le_candWeightAt keys refs blob ctx msg) hj
  omega

@[step]
theorem rust_verify_pass_flat_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (keys : Slice quorum.WeightedKey)
    (refs : Slice quorum.FlatSignatureRef) (blob ctx msg : Slice Std.U8)
    (threshold : quorum.Threshold) (seen : Slice Bool)
    (total_weight : Std.U128) (valid_candidates : Std.Usize) (tally0 : quorum.QuorumTally)
    (hctx : ctx.val.length ≤ 255) (htot : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (hseen_len : seen.val.length = keys.val.length)
    (hseen_zero : ∀ idx (hidx : idx < seen.val.length), seen.val[idx]'hidx = false)
    (htw : total_weight.val = quorumTotalWeight keys.val)
    (ht0_tw : tally0.total_weight = total_weight)
    (ht0_vw : tally0.valid_weight = 0#u128)
    (ht0_rw : tally0.remaining_weight.val = sumRange (candWeightAt keys.val refs.val (sliceToList blob)) refs.val.length)
    (ht0_rw_le : tally0.remaining_weight.val ≤ quorumTotalWeight keys.val)
    (ht0_vv : tally0.verified_valid = 0#usize)
    (ht0_vi : tally0.verified_invalid = 0#usize)
    (hvc_eq : valid_candidates.val = sumRange (candCountAt keys.val refs.val (sliceToList blob)) refs.val.length) :
    quorum.verify_pass_flat B keys refs blob ctx msg threshold seen total_weight valid_candidates tally0 ⦃ res =>
      res.1.total_weight.val = quorumTotalWeight keys.val ∧
      (res.1.accepted = true ↔
        thresholdMeetsMath threshold
          (quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg))
          (quorumTotalWeight keys.val)) ⦄ := by
  unfold quorum.verify_pass_flat
  have htot_le : quorumTotalWeight keys.val ≤ U128.max := quorumTotalWeight_le_u128_max keys
  have hmax_r : refs.val.length ≤ Usize.max := refs.property
  have hvc_le : valid_candidates.val ≤ Usize.max := by
    have hb := valid_candidates.hBounds
    simp only [Usize.max, Usize.numBits]; omega
  let cw := candWeightAt keys.val refs.val (sliceToList blob)
  let cc := candCountAt keys.val refs.val (sliceToList blob)
  let vw := validWeightAt keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg)
  have hcw_tot_le : sumRange cw refs.val.length ≤ quorumTotalWeight keys.val := by
    change sumRange (candWeightAt keys.val refs.val (sliceToList blob)) refs.val.length ≤ _
    omega
  have hfull_vw_le_cw : ∀ k, vw k ≤ cw k := validWeightAt_le_candWeightAt _ _ _ _ _
  have hloop :
      quorum.verify_pass_flat_loop B keys refs blob ctx msg threshold seen total_weight tally0 0#usize 0#u8 0#usize ⦃ res =>
        let (_, tally1, proc, dec) := res
        tally1.total_weight = total_weight ∧
        proc.val ≤ valid_candidates.val ∧
        (dec = 1#u8 → thresholdMeetsMath threshold (quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg)) (quorumTotalWeight keys.val)) ∧
        (dec = 2#u8 → ¬ thresholdMeetsMath threshold (quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg)) (quorumTotalWeight keys.val)) ∧
        (dec ≠ 1#u8 → dec ≠ 2#u8 → tally1.valid_weight.val = quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg)) ⦄ := by
    unfold quorum.verify_pass_flat_loop
    apply loop.spec_decr_nat
      (inv := fun st =>
        let (s, t, proc, dec, j) := st
        j.val ≤ refs.val.length ∧
        seenMatchesPrefix keys.val.length refs.val j.val s.val ∧
        t.total_weight = total_weight ∧
        t.valid_weight.val = sumRange vw j.val ∧
        t.remaining_weight.val = sumRange cw refs.val.length - sumRange cw j.val ∧
        proc.val = sumRange cc j.val ∧
        t.verified_valid.val + t.verified_invalid.val = proc.val ∧
        (dec = 0#u8 ∨ dec = 1#u8 ∨ dec = 2#u8) ∧
        (dec = 1#u8 → thresholdMeetsMath threshold (quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg)) (quorumTotalWeight keys.val)) ∧
        (dec = 2#u8 → ¬ thresholdMeetsMath threshold (quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg)) (quorumTotalWeight keys.val)))
      (measure := fun st => if st.2.2.2.1 = 0#u8 then refs.val.length - st.2.2.2.2.val + 1 else 0)
    · intro ⟨s, t, proc, dec, j⟩ ⟨hj, hseen, ht_tw, ht_vw, ht_rw, hproc, hvvi, hdec_cases, hdec1, hdec2⟩
      unfold quorum.verify_pass_flat_loop.body
      by_cases hlt : j < Slice.len refs
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < refs.val.length := hlt
        by_cases hd0 : dec = 0#u8
        · subst hd0; simp only [↓reduceIte]
          step as ⟨item, hitem⟩; subst hitem
          step with rust_flat_sig_slice_spec blob (refs.val[j.val]'hjv).sig_offset (refs.val[j.val]'hjv).sig_len as ⟨osig, hosig⟩
          cases osig with
          | none =>
            simp only []
            have hnot_cand : ¬ isCandAt keys.val refs.val (sliceToList blob) j.val := by
              rintro ⟨_, _, hoff, hlen, _⟩; rw [sliceToList_length] at hoff hlen; exact hosig ⟨hoff, hlen⟩
            have hnot_val : ¬ isValidAt keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) j.val :=
              fun hv => hnot_cand (isCandAt_of_isValidAt hv)
            have hcw0 : cw j.val = 0 := candWeightAt_eq_zero hnot_cand
            have hcc0 : cc j.val = 0 := candCountAt_eq_zero hnot_cand
            have hvw0 : vw j.val = 0 := validWeightAt_eq_zero hnot_val
            by_cases hin : (refs.val[j.val]'hjv).signer_index < Slice.len keys
            · simp only [hin, ↓reduceIte]; have hinv : (refs.val[j.val]'hjv).signer_index.val < keys.val.length := hin
              have hslen : s.val.length = keys.val.length := hseen.1
              step as ⟨b, hb⟩
              by_cases hbt : b = true
              · subst hbt; simp only [↓reduceIte]
                step as ⟨j1, hj1⟩
                refine ⟨by omega, ?_, ht_tw, ?_, ?_, ?_, hvvi, Or.inl trivial, hdec1, hdec2, by simp; omega⟩
                · rw [hj1]; exact seenMatchesPrefix_step_skip hseen hjv (Or.inr ⟨hinv, by rw [← hb]⟩)
                · rw [hj1]; simp only [sumRange, hvw0]; omega
                · rw [hj1]; simp only [sumRange, hcw0]; omega
                · rw [hj1]; simp only [sumRange, hcc0]; omega
              · have hbf : b = false := by cases b <;> simp_all
                subst hbf; simp only [Bool.false_eq_true, ↓reduceIte]
                step as ⟨s1, hs1⟩
                step as ⟨j1, hj1⟩
                refine ⟨by omega, ?_, ht_tw, ?_, ?_, ?_, hvvi, Or.inl trivial, hdec1, hdec2, by simp; omega⟩
                · rw [hj1, hs1, Slice.set_val_eq]; exact seenMatchesPrefix_step_set hseen hjv hinv
                · rw [hj1]; simp only [sumRange, hvw0]; omega
                · rw [hj1]; simp only [sumRange, hcw0]; omega
                · rw [hj1]; simp only [sumRange, hcc0]; omega
            · simp only [hin, ↓reduceIte]
              have hout : ¬ ((refs.val[j.val]'hjv).signer_index.val < keys.val.length) := hin
              step as ⟨j1, hj1⟩
              refine ⟨by omega, ?_, ht_tw, ?_, ?_, ?_, hvvi, Or.inl trivial, hdec1, hdec2, by simp; omega⟩
              · rw [hj1]; exact seenMatchesPrefix_step_skip hseen hjv (Or.inl hout)
              · rw [hj1]; simp only [sumRange, hvw0]; omega
              · rw [hj1]; simp only [sumRange, hcw0]; omega
              · rw [hj1]; simp only [sumRange, hcc0]; omega
          | some sig =>
            simp only []
            obtain ⟨hoff, hlen_le, hsig_eq⟩ := hosig
            step with rust_prescreen_one_parts_spec keys s (refs.val[j.val]'hjv).signer_index sig hseen.1 as ⟨o1, s1, hs1_all⟩
            rcases hs1_all with ⟨hs1_len, hs1_spec⟩
            split at hs1_spec
            · rename_i hin
              split at hs1_spec
              · rename_i hseen_b
                rcases hs1_spec with ⟨rfl, rfl⟩
                step as ⟨j1, hj1⟩
                have hnot_fe : ¬ isFirstEncounter keys.val.length refs.val j.val := by
                  rw [isFirstEncounter_iff_unseen hseen hjv]; rintro ⟨_, hf⟩; exact Bool.false_ne_true (hf.symm.trans hseen_b)
                have hnot_cand : ¬ isCandAt keys.val refs.val (sliceToList blob) j.val := fun h => hnot_fe h.1
                have hnot_val : ¬ isValidAt keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) j.val :=
                  fun h => hnot_fe h.1
                refine ⟨by omega, ?_, ht_tw, ?_, ?_, ?_, hvvi, Or.inl trivial, hdec1, hdec2, by simp; omega⟩
                · rw [hj1]; exact seenMatchesPrefix_step_skip hseen hjv (Or.inr ⟨hin, hseen_b⟩)
                · rw [hj1]; simp only [sumRange, show vw j.val = 0 from validWeightAt_eq_zero hnot_val]; omega
                · rw [hj1]; simp only [sumRange, show cw j.val = 0 from candWeightAt_eq_zero hnot_cand]; omega
                · rw [hj1]; simp only [sumRange, show cc j.val = 0 from candCountAt_eq_zero hnot_cand]; omega
              · rename_i hseen_nb
                have hseen_f : s.val[(refs.val[j.val]'hjv).signer_index.val]'(by have := hseen.1; omega) = false :=
                  Bool.eq_false_iff.mpr hseen_nb
                rcases hs1_spec with ⟨hs1_val, ho1⟩
                have hfe : isFirstEncounter keys.val.length refs.val j.val :=
                  (isFirstEncounter_iff_unseen hseen hjv).mpr ⟨hin, hseen_f⟩
                have hseen1 : seenMatchesPrefix keys.val.length refs.val (j.val + 1) s1.val := by
                  rw [hs1_val]; exact seenMatchesPrefix_step_set hseen hjv hin
                cases o1 with
                | none =>
                  simp only []
                  step as ⟨j1, hj1⟩
                  have hnot_cand : ¬ isCandAt keys.val refs.val (sliceToList blob) j.val := by
                    rintro ⟨_, hw, _, _, hps⟩
                    rcases ho1 with hw0 | hpnone
                    · omega
                    · have hps' : (BlincsSpec.parseHeaderSpec (sliceToList sig)).isSome = true := hsig_eq ▸ hps
                      rw [hpnone] at hps'; cases hps'
                  have hnot_val : ¬ isValidAt keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) j.val :=
                    fun h => hnot_cand (isCandAt_of_isValidAt h)
                  refine ⟨by omega, by rw [hj1]; exact hseen1, ht_tw, ?_, ?_, ?_, hvvi, Or.inl trivial, hdec1, hdec2, by simp; omega⟩
                  · rw [hj1]; simp only [sumRange, show vw j.val = 0 from validWeightAt_eq_zero hnot_val]; omega
                  · rw [hj1]; simp only [sumRange, show cw j.val = 0 from candWeightAt_eq_zero hnot_cand]; omega
                  · rw [hj1]; simp only [sumRange, show cc j.val = 0 from candCountAt_eq_zero hnot_cand]; omega
                | some cand =>
                  rcases cand with ⟨weight, vk, hdr⟩
                  rcases ho1 with ⟨hw_eq, hw_pos, hvk_eq, hvalid_hdr, hsig_len, hparse_some⟩
                  simp only []
                  have hwv_eq : weight.val = (keys.val[(refs.val[j.val]'hjv).signer_index.val]'hin).weight.val :=
                    congrArg UScalar.val hw_eq
                  have hcand : isCandAt keys.val refs.val (sliceToList blob) j.val := by
                    refine ⟨hfe, by omega, by rw [sliceToList_length]; exact hoff, by rw [sliceToList_length]; exact hlen_le, ?_⟩
                    have hps' : (BlincsSpec.parseHeaderSpec (sliceToList sig)).isSome = true := by rw [hparse_some]; rfl
                    exact hsig_eq ▸ hps'
                  have hcw_j : cw j.val = weight.val := by
                    have h1 := candWeightAt_eq_weight hcand
                    exact h1.trans hwv_eq.symm
                  have hcc_j : cc j.val = 1 := candCountAt_eq_one hcand
                  have hcc_le_vc : sumRange cc (j.val + 1) ≤ valid_candidates.val := by
                    rw [hvc_eq]; exact sumRange_le_of_le cc (by omega)
                  have hcw_le_tot : sumRange cw (j.val + 1) ≤ sumRange cw refs.val.length :=
                    sumRange_le_of_le cw (by omega)
                  have hproc_add : proc.val + 1 ≤ Usize.max := by
                    simp only [sumRange, hcc_j] at hcc_le_vc; omega
                  step as ⟨proc1, hproc1⟩
                  step with rust_verify_parsed_with_spec B hB vk hdr ctx msg sig hvalid_hdr hsig_len hctx htot as ⟨ok1, hok1⟩
                  have hvis_iff : ok1 = true ↔ isValidAt keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) j.val := by
                    have hv_eq : BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList msg) (sliceToList sig) = ok1 := by
                      unfold BlincsSpec.verifySpec
                      simp only [show ¬ ((sliceToList ctx).length > 255) by rw [sliceToList_length]; omega, ↓reduceIte, hparse_some]
                      exact hok1.symm
                    constructor
                    · intro hok
                      refine ⟨hfe, by omega, by rw [sliceToList_length]; exact hoff, by rw [sliceToList_length]; exact hlen_le, ?_⟩
                      have hv1 : BlincsSpec.verifySpec (bytesToList (keys.val[(refs.val[j.val]'hjv).signer_index.val]'hin).key) (sliceToList ctx) (sliceToList msg) (sliceToList sig) = true :=
                        hvk_eq ▸ (hv_eq.trans hok)
                      exact hsig_eq ▸ hv1
                    · rintro ⟨_, _, _, _, hv⟩
                      have hv1 : BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList msg) (sliceToList sig) = true := by
                        rw [hvk_eq]; exact hsig_eq ▸ hv
                      rw [hv_eq] at hv1; exact hv1
                  have hvw_j : vw j.val = if ok1 then weight.val else 0 := by
                    by_cases hok : ok1 = true
                    · subst hok; simp only [↓reduceIte]
                      have h1 := validWeightAt_eq_weight (hvis_iff.mp rfl)
                      exact h1.trans hwv_eq.symm
                    · have hokf : ok1 = false := by cases ok1 <;> simp_all
                      subst hokf; simp only [Bool.false_eq_true, ↓reduceIte]
                      exact validWeightAt_eq_zero (fun hv => by have := hvis_iff.mpr hv; cases this)
                  have hrec : quorum.QuorumTally.record t weight ok1 ⦃ t2 =>
                      t2.total_weight = total_weight ∧
                      t2.valid_weight.val = sumRange vw (j.val + 1) ∧
                      t2.remaining_weight.val = sumRange cw refs.val.length - sumRange cw (j.val + 1) ∧
                      t2.verified_valid.val + t2.verified_invalid.val = proc1.val ⦄ := by
                    unfold quorum.QuorumTally.record
                    have hfrom : lift (core.convert.num.FromU128U64.from weight) ⦃ w128 => w128.val = weight.val ⦄ := by
                      apply wp_ok; rfl
                    step with hfrom as ⟨w128, hw128⟩
                    have hsub_ok : w128.val ≤ t.remaining_weight.val := by
                      simp only [sumRange, hcw_j] at hcw_le_tot; omega
                    step as ⟨rw1, hrw1⟩
                    have hvw_le_cw_j : sumRange vw j.val ≤ sumRange cw j.val := sumRange_mono hfull_vw_le_cw j.val
                    have hvw_add_le : t.valid_weight.val + w128.val ≤ U128.max := by
                      simp only [sumRange, hcw_j] at hcw_le_tot; omega
                    cases ok1 with
                    | true =>
                      simp only [↓reduceIte]
                      step as ⟨vw1, hvw1⟩
                      step as ⟨vv1, hvv1⟩
                      refine ⟨ht_tw, ?_, ?_, by omega⟩
                      · simp only [sumRange, hvw_j, ↓reduceIte]; omega
                      · simp only [sumRange, hcw_j]; omega
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      step as ⟨vi1, hvi1⟩
                      refine ⟨ht_tw, ?_, ?_, by omega⟩
                      · simp only [sumRange, hvw_j, Bool.false_eq_true, ↓reduceIte]; omega
                      · simp only [sumRange, hcw_j]; omega
                  step with hrec as ⟨t2, ht2_tw, ht2_vw, ht2_rw, ht2_vvi⟩
                  have hsand := quorumValidWeight_sandwich keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) (show j.val + 1 ≤ refs.val.length by omega)
                  step with rust_threshold_meets_iff_math threshold t2.valid_weight total_weight as ⟨b_acc, hb_acc⟩
                  by_cases hba : b_acc = true
                  · subst hba; simp only [↓reduceIte]
                    step as ⟨j1, hj1⟩
                    have hmeet_full : thresholdMeetsMath threshold (quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg)) (quorumTotalWeight keys.val) :=
                      thresholdMeetsMath_mono (v1 := t2.valid_weight.val) (by rw [ht2_vw]; exact hsand.1) (by rw [← htw]; exact hb_acc.mp rfl)
                    refine ⟨by omega, by rw [hj1]; exact hseen1, ht2_tw, by rw [hj1]; exact ht2_vw, by rw [hj1]; exact ht2_rw, ?_, ht2_vvi, Or.inr (Or.inl trivial), fun _ => hmeet_full, ?_, ?_⟩
                    · rw [hj1]; simp only [sumRange, hcc_j]; omega
                    · intro h; cases h
                    · simp only [show (1#u8 = 0#u8) = False by decide, ↓reduceIte]; omega
                  · have hbaf : b_acc = false := by cases b_acc <;> simp_all
                    subst hbaf; simp only [Bool.false_eq_true, ↓reduceIte]
                    have hvw_le_cw1 : sumRange vw (j.val + 1) ≤ sumRange cw (j.val + 1) := sumRange_mono hfull_vw_le_cw (j.val + 1)
                    have hmaxp_le : t2.valid_weight.val + t2.remaining_weight.val ≤ U128.max := by
                      rw [ht2_vw, ht2_rw]
                      change sumRange vw (j.val + 1) + (sumRange cw refs.val.length - sumRange cw (j.val + 1)) ≤ U128.max
                      omega
                    step as ⟨maxp, hmaxp⟩
                    step with rust_threshold_can_reach_iff_math threshold maxp total_weight as ⟨b_cr, hb_cr⟩
                    by_cases hcr : b_cr = true
                    · subst hcr; simp only [↓reduceIte]
                      step as ⟨j1, hj1⟩
                      refine ⟨by omega, by rw [hj1]; exact hseen1, ht2_tw, by rw [hj1]; exact ht2_vw, by rw [hj1]; exact ht2_rw, ?_, ht2_vvi, Or.inl trivial, hdec1, hdec2, by simp; omega⟩
                      rw [hj1]; simp only [sumRange, hcc_j]; omega
                    · have hcrf : b_cr = false := by cases b_cr <;> simp_all
                      subst hcrf; simp only [Bool.false_eq_true, ↓reduceIte]
                      step as ⟨j1, hj1⟩
                      have hnot_full : ¬ thresholdMeetsMath threshold (quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg)) (quorumTotalWeight keys.val) := by
                        intro hm
                        have hle_maxp : quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) ≤ maxp.val := by
                          rw [hmaxp, ht2_vw, ht2_rw]; exact hsand.2
                        have hm2 := thresholdMeetsMath_mono hle_maxp hm
                        rw [← htw] at hm2
                        have := hb_cr.mpr hm2; cases this
                      refine ⟨by omega, by rw [hj1]; exact hseen1, ht2_tw, by rw [hj1]; exact ht2_vw, by rw [hj1]; exact ht2_rw, ?_, ht2_vvi, Or.inr (Or.inr trivial), ?_, fun _ => hnot_full, ?_⟩
                      · rw [hj1]; simp only [sumRange, hcc_j]; omega
                      · intro h; cases h
                      · simp only [show (2#u8 = 0#u8) = False by decide, ↓reduceIte]; omega
            · rename_i hin
              rcases hs1_spec with ⟨rfl, rfl⟩
              step as ⟨j1, hj1⟩
              have hnot_cand : ¬ isCandAt keys.val refs.val (sliceToList blob) j.val := fun h => hin h.1.2.1
              have hnot_val : ¬ isValidAt keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) j.val := fun h => hin h.1.2.1
              refine ⟨by omega, ?_, ht_tw, ?_, ?_, ?_, hvvi, Or.inl trivial, hdec1, hdec2, by simp; omega⟩
              · rw [hj1]; exact seenMatchesPrefix_step_skip hseen hjv (Or.inl hin)
              · rw [hj1]; simp only [sumRange, show vw j.val = 0 from validWeightAt_eq_zero hnot_val]; omega
              · rw [hj1]; simp only [sumRange, show cw j.val = 0 from candWeightAt_eq_zero hnot_cand]; omega
              · rw [hj1]; simp only [sumRange, show cc j.val = 0 from candCountAt_eq_zero hnot_cand]; omega
        · simp only [hd0, ↓reduceIte]; apply wp_ok; dsimp only
          have hproc_le : proc.val ≤ valid_candidates.val := by rw [hproc, hvc_eq]; exact sumRange_le_of_le cc hj
          refine ⟨ht_tw, hproc_le, hdec1, hdec2, fun hne1 hne2 => ?_⟩
          rcases hdec_cases with rfl | rfl | rfl
          · exact absurd rfl hd0
          · exact absurd rfl hne1
          · exact absurd rfl hne2
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hj_eq : j.val = refs.val.length := by have : ¬ (j.val < refs.val.length) := hlt; omega
        have hproc_le : proc.val ≤ valid_candidates.val := by rw [hproc, hvc_eq, hj_eq]
        refine ⟨ht_tw, hproc_le, hdec1, hdec2, fun _ _ => ?_⟩
        rw [ht_vw, hj_eq]; rfl
    · refine ⟨Nat.zero_le _, seenMatchesPrefix_zero keys.val.length refs.val seen.val hseen_len hseen_zero,
        ht0_tw, by rw [ht0_vw]; rfl, by rw [ht0_rw]; simp [sumRange, cw], rfl,
        by rw [ht0_vv, ht0_vi]; rfl, Or.inl rfl, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
  step with hloop as ⟨s1, t1, proc, dec, hres⟩
  rcases hres with ⟨ht1_tw, hproc_le, hdec1, hdec2, hdec0⟩
  have hfin : ∀ (t : quorum.QuorumTally) (acc : Bool) (sk : Std.Usize),
      quorum.QuorumTally.finish t acc sk ⦃ qo => qo.total_weight = t.total_weight ∧ qo.accepted = acc ⦄ := by
    intro t acc sk; unfold quorum.QuorumTally.finish; apply wp_ok; exact ⟨rfl, rfl⟩
  by_cases hd1 : dec = 1#u8
  · simp only [hd1, ↓reduceIte]
    step as ⟨sk, hsk⟩
    step with hfin t1 true sk as ⟨qo, hqo_tw, hqo_acc⟩
    refine ⟨by rw [hqo_tw, ht1_tw, htw], ?_⟩
    rw [hqo_acc]; exact Iff.intro (fun _ => hdec1 hd1) (fun _ => rfl)
  · simp only [hd1, ↓reduceIte]
    by_cases hd2 : dec = 2#u8
    · simp only [hd2, ↓reduceIte]
      step as ⟨sk, hsk⟩
      step with hfin t1 false sk as ⟨qo, hqo_tw, hqo_acc⟩
      refine ⟨by rw [hqo_tw, ht1_tw, htw], ?_⟩
      rw [hqo_acc]; exact Iff.intro (fun h => by cases h) (fun hm => False.elim (hdec2 hd2 hm))
    · simp only [hd2, ↓reduceIte]
      step with rust_threshold_meets_iff_math threshold t1.valid_weight total_weight as ⟨b, hb⟩
      step with hfin t1 b 0#usize as ⟨qo, hqo_tw, hqo_acc⟩
      refine ⟨by rw [hqo_tw, ht1_tw, htw], ?_⟩
      rw [hqo_acc]; rw [hdec0 hd1 hd2, htw] at hb
      exact hb

/-- End-to-end weighted-threshold quorum verification soundness & completeness for ANY
    `VerifyBackendSound B`: proves exact equivalence with `quorumSpec` across uniform
    first-encounter deduplication, upfront prescreen short-circuiting, overflow-free `u128`
    threshold arithmetic, and dual-direction short-circuiting! -/
theorem rust_verify_quorum_flat_with_iff_spec {T : Type _} (B : blincs_verify_kernels.VerifyBackend T)
    (hB : VerifyBackendSound B) (keys : Slice quorum.WeightedKey)
    (refs : Slice quorum.FlatSignatureRef) (blob ctx msg : Slice Std.U8)
    (threshold : quorum.Threshold) (seen : Slice Bool)
    (hseen_len : seen.val.length = keys.val.length)
    (htot : ctx.val.length ≤ 255 → 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    quorum.verify_quorum_flat_with B keys refs blob ctx msg threshold seen ⦃ res =>
      res.1.total_weight.val = quorumTotalWeight keys.val ∧
      (res.1.accepted = true ↔
        quorumSpec keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) threshold) ⦄ := by
  unfold quorum.verify_quorum_flat_with
  have hlen_eq : Slice.len seen = Slice.len keys := UScalar.eq_of_val_eq hseen_len
  have hfin : ∀ (t : quorum.QuorumTally) (acc : Bool) (sk : Std.Usize),
      quorum.QuorumTally.finish t acc sk ⦃ qo => qo.total_weight = t.total_weight ∧ qo.accepted = acc ⦄ := by
    intro t acc sk; unfold quorum.QuorumTally.finish; apply wp_ok; exact ⟨rfl, rfl⟩
  have hma : massert (Slice.len seen = Slice.len keys) ⦃ _ => True ⦄ := by
    simp only [hlen_eq, massert, ↓reduceIte]; apply wp_ok; trivial
  step with hma
  step with rust_clear_seen_spec seen as ⟨seen1, hs1_len, hs1_zero⟩
  step with rust_sum_key_weights_spec keys as ⟨tw, htw⟩
  have hnew : quorum.QuorumTally.new tw ⦃ t =>
      t = { total_weight := tw, valid_weight := 0#u128, remaining_weight := 0#u128,
            verified_valid := 0#usize, verified_invalid := 0#usize, rejected_prescreen := 0#usize } ⦄ := by
    unfold quorum.QuorumTally.new; apply wp_ok; rfl
  step with hnew as ⟨tally0, ht0_eq⟩
  have ht0_tw : tally0.total_weight = tw := by rw [ht0_eq]
  have ht0_vw : tally0.valid_weight = 0#u128 := by rw [ht0_eq]
  have ht0_vv : tally0.verified_valid = 0#usize := by rw [ht0_eq]
  have ht0_vi : tally0.verified_invalid = 0#usize := by rw [ht0_eq]
  step with rust_threshold_required_weight_spec threshold tw as ⟨oreq, horeq⟩
  cases oreq with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    step with hfin { tally0 with rejected_prescreen := Slice.len refs } false 0#usize as ⟨qo, hqo_tw, hqo_acc⟩
    refine ⟨by rw [hqo_tw, ht0_tw, htw], ?_⟩
    rw [hqo_acc]; exact Iff.intro (fun h => by cases h) (fun ⟨_, hm⟩ => by rw [← htw] at hm; exact False.elim (horeq _ hm))
  | some req =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have hmax_ctx : shape.MAX_CTX_LEN.val = 255 := by unfold shape.MAX_CTX_LEN; rfl
    have hctx_len : (Slice.len ctx).val = ctx.val.length := rfl
    by_cases hctx_gt : Slice.len ctx > shape.MAX_CTX_LEN
    · simp only [hctx_gt, ↓reduceIte]
      step with hfin { tally0 with rejected_prescreen := Slice.len refs } false 0#usize as ⟨qo, hqo_tw, hqo_acc⟩
      have hgt : 255 < ctx.val.length := by have : shape.MAX_CTX_LEN.val < (Slice.len ctx).val := hctx_gt; omega
      refine ⟨by rw [hqo_tw, ht0_tw, htw], ?_⟩
      rw [hqo_acc]; refine Iff.intro (fun h => by cases h) (fun ⟨hc, _⟩ => ?_)
      rw [sliceToList_length] at hc; omega
    · simp only [hctx_gt, ↓reduceIte]
      have hctx : ctx.val.length ≤ 255 := by have : ¬ (shape.MAX_CTX_LEN.val < (Slice.len ctx).val) := hctx_gt; omega
      have htot_ok := htot hctx
      step with rust_prescreen_pass_flat_spec keys refs blob seen1 (by rw [hs1_len, hseen_len]) hs1_zero as
        ⟨rem_w, vc, rp, seen2, hpre_all⟩
      rcases hpre_all with ⟨hs2_len, hrem_eq, hrem_le, hvc_eq, _⟩
      step with rust_threshold_can_reach_iff_math threshold rem_w tw as ⟨b_cr, hb_cr⟩
      by_cases hcr : b_cr = true
      · subst hcr; simp only [↓reduceIte]
        step with rust_clear_seen_spec seen2 as ⟨seen3, hs3_len, hs3_zero⟩
        step with rust_verify_pass_flat_spec B hB keys refs blob ctx msg threshold seen3 tw vc
          { tally0 with remaining_weight := rem_w, rejected_prescreen := rp }
          hctx htot_ok (by rw [hs3_len, hs2_len]) hs3_zero htw ht0_tw ht0_vw hrem_eq hrem_le ht0_vv ht0_vi hvc_eq
          as ⟨res_v, hqo_tw, hqo_iff⟩
        refine ⟨hqo_tw, ?_⟩
        unfold quorumSpec
        have hctx_list : (sliceToList ctx).length ≤ 255 := by rw [sliceToList_length]; exact hctx
        exact hqo_iff.trans (Iff.intro (fun hm => ⟨hctx_list, hm⟩) (fun ⟨_, hm⟩ => hm))
      · have hcrf : b_cr = false := by cases b_cr <;> simp_all
        subst hcrf; simp only [Bool.false_eq_true, ↓reduceIte]
        step with hfin { tally0 with remaining_weight := rem_w, rejected_prescreen := rp } false vc as ⟨qo, hqo_tw, hqo_acc⟩
        refine ⟨by rw [hqo_tw, ht0_tw, htw], ?_⟩
        rw [hqo_acc]; refine Iff.intro (fun h => by cases h) (fun ⟨_, hm⟩ => ?_)
        have hle_rem : quorumValidWeight keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) ≤ rem_w.val := by
          rw [hrem_eq]; exact sumRange_mono (validWeightAt_le_candWeightAt _ _ _ _ _) refs.val.length
        have hm2 := thresholdMeetsMath_mono hle_rem hm
        rw [← htw] at hm2
        exact hb_cr.mpr hm2

/-- End-to-end weighted-threshold quorum verification theorem for `quorum::verify_quorum_flat`
    AND live-extracted `crates/blincs-verify-kernels/src/servil.rs` (`Blake3ServilBackend`),
    for EVERY sound `Blake3CoreVerifyHost`, with zero unproven axioms. -/
theorem rust_verify_quorum_flat_iff_spec [host : Blake3CoreVerifyHost]
    (hCore : BlincsServilVerifyProof.Blake3CoreVerifySound)
    (keys : Slice quorum.WeightedKey)
    (refs : Slice quorum.FlatSignatureRef) (blob ctx msg : Slice Std.U8)
    (threshold : quorum.Threshold) (seen : Slice Bool)
    (hseen_len : seen.val.length = keys.val.length)
    (htot : ctx.val.length ≤ 255 → 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    quorum.verify_quorum_flat keys refs blob ctx msg threshold seen ⦃ res =>
      res.1.total_weight.val = quorumTotalWeight keys.val ∧
      (res.1.accepted = true ↔
        quorumSpec keys.val refs.val (sliceToList blob) (sliceToList ctx) (sliceToList msg) threshold) ⦄ :=
  rust_verify_quorum_flat_with_iff_spec _
    (BlincsServilVerifyProof.rust_servil_verify_backend_sound hCore) keys refs blob ctx msg threshold seen hseen_len htot

end BlincsQuorumProof
