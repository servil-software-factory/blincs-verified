import Aeneas
import BlincsSpec
import BlincsFlagshipVerify
import BlincsSignerVerify
import SignerSpec
import SignerBridge
import SignerBackendProof
import ServilSignerProof
import SignerCoreProof
import EndToEndFlagshipProof
import StreamingVerifierProof

/-!
# End-to-End Formal Verification of the `#![no_std]` `CompactSigningKey` Signer

Proves complete functional correctness, C1/C2 integrity checks, non-panic, and
parametric end-to-end Rust signer -> Rust verifier (one-shot `VerifyingKey::verify`
and streaming `Verifier::verify`) round-trip completeness (conditional on the backend
soundness contracts, with constructive non-vacuity witnesses inside Lean) over the live
Charon+Aeneas extraction (`BlincsSignerVerify.lean` + `BlincsFlagshipVerify.lean`).
-/

set_option linter.concreteInstances false

namespace BlincsSignerProof

open Aeneas
open Aeneas.Std
open Aeneas.Std.WP
open Result (ok fail)
open BlincsSpec
open BlincsServilSignerProof
open BlincsSignerSpec
open BlincsFlagshipProof
open BlincsSignerBridge
open BlincsSignerBackendProof

/-! ### 1. Compact Volatile `[10, 10, 14]` Constants, `heap_slot`, and `CompactKeyValid` -/

private theorem usize_numBits_ge32 : 32 ≤ System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> omega

private theorem u64ToUInt64_eq_ofNat (w : Std.U64) : u64ToUInt64 w = UInt64.ofNat w.val := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change w.bv.toNat = w.bv.toNat % 2 ^ 64
  exact (Nat.mod_eq_of_lt w.bv.isLt).symm

private theorem nat_xor_one_lt_pow {k x : Nat} (hk : 1 ≤ k) (hx : x < 2 ^ k) : x ^^^ 1 < 2 ^ k := by
  have heven : 2 ^ k % 2 = 0 := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ', show (k - 1).succ = k by omega]
    omega
  by_cases h : x % 2 = 0
  · rw [nat_xor_one_even x h]; omega
  · have h1 : x % 2 = 1 := by omega
    rw [nat_xor_one_odd x h1]; omega

private theorem wp_exists_ok {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem ucast_u8_val {t : UScalarTy} (x : UScalar t) (hx : x.val < 256) :
    (UScalar.cast .U8 x).val = x.val := by
  change (BitVec.setWidth 8 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hx

private theorem ucast_usize_val {t : UScalarTy} (x : UScalar t) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  have hnb := usize_numBits_ge32
  change (BitVec.setWidth UScalarTy.Usize.numBits x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide : 0 < 2) hnb
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hx hpow)

private theorem ucast_u64_val {t : UScalarTy} (x : UScalar t) (hx : x.val < 2 ^ 64) :
    (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hx

private theorem array_index_usize_eq {α : Type _} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < a.val.length) :
    Array.index_usize a i = ok (a.val[i.val]'hi) := by
  have hspec : Array.index_usize a i ⦃ v => v = a.val[i.val]'hi ⦄ := by
    step as ⟨v, hv⟩; exact hv
  rcases wp_exists_ok hspec with ⟨v, hv_eq, hv⟩
  rw [hv_eq, hv]

theorem vol_h0_spec : blincs.params.VOL_H0 ⦃ v => v.val = 10 ⦄ := by
  unfold blincs.params.VOL_H0 blincs.blincs_verify.shape.Shape.height
    blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14
  have hmax := usize_max_ge
  step as ⟨d_u, hd_u⟩
  have hlt : 0#usize < d_u := by rw [hd_u]; scalar_tac
  simp only [hlt, ↓reduceIte]
  step as ⟨h, hh⟩
  have h10 : h.val = 10 := by rw [hh]; rfl
  scalar_tac

theorem vol_h1_spec : blincs.params.VOL_H1 ⦃ v => v.val = 10 ⦄ := by
  unfold blincs.params.VOL_H1 blincs.blincs_verify.shape.Shape.height
    blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14
  have hmax := usize_max_ge
  step as ⟨d_u, hd_u⟩
  have hlt : 1#usize < d_u := by rw [hd_u]; scalar_tac
  simp only [hlt, ↓reduceIte]
  step as ⟨h, hh⟩
  have h10 : h.val = 10 := by rw [hh]; rfl
  scalar_tac

theorem vol_h2_spec : blincs.params.VOL_H2 ⦃ v => v.val = 14 ⦄ := by
  unfold blincs.params.VOL_H2 blincs.blincs_verify.shape.Shape.height
    blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14
  have hmax := usize_max_ge
  step as ⟨d_u, hd_u⟩
  have hlt : 2#usize < d_u := by rw [hd_u]; scalar_tac
  simp only [hlt, ↓reduceIte]
  step as ⟨h, hh⟩
  have h14 : h.val = 14 := by rw [hh]; rfl
  scalar_tac

theorem vol_l2_leaves_spec : blincs.params.VOL_L2_LEAVES ⦃ v => v.val = 16384 ⦄ := by
  unfold blincs.params.VOL_L2_LEAVES
  have hnb := usize_numBits_ge32
  have hmax := usize_max_ge
  step with vol_h2_spec as ⟨h2, hh2⟩
  step as ⟨v, hv, _⟩
  have hsh : v.val = (1 <<< h2.val) % Usize.size := hv
  rw [Nat.shiftLeft_eq, Nat.one_mul, hh2] at hsh
  have hlt : 2 ^ 14 < Usize.size := by scalar_tac
  rw [hsh, Nat.mod_eq_of_lt hlt]; decide

theorem compact_cache_slots_spec : blincs.params.COMPACT_CACHE_SLOTS ⦃ v => v.val = 256 ⦄ := by
  unfold blincs.params.COMPACT_CACHE_SLOTS blincs.params.COMPACT_CACHE_MIN_H
  have hnb := usize_numBits_ge32
  have hmax := usize_max_ge
  step with vol_h2_spec as ⟨h2, hh2⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨v, hv, _⟩
  have hsh : v.val = (1 <<< i2.val) % Usize.size := hv
  rw [Nat.shiftLeft_eq, Nat.one_mul, show i2.val = 8 by omega] at hsh
  have hlt : 2 ^ 8 < Usize.size := by scalar_tac
  rw [hsh, Nat.mod_eq_of_lt hlt]; decide

theorem compact_cache_sub_leaves_spec : blincs.params.COMPACT_CACHE_SUB_LEAVES ⦃ v => v.val = 128 ⦄ := by
  unfold blincs.params.COMPACT_CACHE_SUB_LEAVES blincs.params.COMPACT_CACHE_MIN_H
  have hnb := usize_numBits_ge32
  have hmax := usize_max_ge
  step as ⟨v, hv, _⟩
  have hsh : v.val = (1 <<< 7) % Usize.size := hv
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hsh
  have hlt : 2 ^ 7 < Usize.size := by scalar_tac
  rw [hsh, Nat.mod_eq_of_lt hlt]; decide

theorem fors_section_len_spec : blincs.blincs_verify.shape.FORS_SECTION_LEN ⦃ v => v.val = 2288 ⦄ := by
  unfold blincs.blincs_verify.shape.FORS_SECTION_LEN
    blincs.blincs_verify.shape.FORS_A blincs.blincs_verify.shape.FORS_K blincs.blincs_verify.shape.N
  have hmax := usize_max_ge
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨v, hv⟩
  omega

theorem wots_layer_len_spec : blincs.blincs_verify.shape.WOTS_LAYER_LEN ⦃ v => v.val = 1024 ⦄ := by
  unfold blincs.blincs_verify.shape.WOTS_LAYER_LEN
    blincs.blincs_verify.shape.WOTS_LEN blincs.blincs_verify.shape.N
  have hmax := usize_max_ge
  step as ⟨v, hv⟩; omega

theorem rust_heap_slot_spec (hl h u : Std.Usize)
    (hh : h.val ≤ hl.val) (hd : hl.val - h.val ≤ 14) (hu : u.val < 2 ^ (hl.val - h.val)) :
    blincs.params.heap_slot hl h u ⦃ s => s.val = 2 ^ (hl.val - h.val) + u.val ⦄ := by
  unfold blincs.params.heap_slot
  have hnb := usize_numBits_ge32
  have hmax := usize_max_ge
  step as ⟨d, hd_eq⟩
  step as ⟨p, hp, _⟩
  have hpv : p.val = 2 ^ (hl.val - h.val) := by
    have hsh : p.val = (1 <<< d.val) % Usize.size := hp
    rw [Nat.shiftLeft_eq, Nat.one_mul, hd_eq] at hsh
    have hle : 2 ^ (hl.val - h.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have hlt : 2 ^ (hl.val - h.val) < Usize.size := by scalar_tac
    rw [hsh, Nat.mod_eq_of_lt hlt]
  have hsum : p.val + u.val ≤ Usize.max := by
    have hle : 2 ^ (hl.val - h.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega
  step as ⟨s, hs⟩
  omega

private theorem array_repeat_getElem {α : Type _} {n : Std.Usize} (a : α) (i : Nat) (hi : i < n.val) :
    (Array.repeat n a).val[i]'(by rw [(Array.repeat n a).property]; exact hi) = a := by
  simp [Array.repeat]

/-- Well-formedness invariant for a `CompactSigningKey` derived from `seed`. -/
def CompactKeyValid (seed : Array Std.U8 32#usize) (csk : blincs.compact.CompactSigningKey) : Prop :=
  let P := derivePSpec (bytesToList seed) compactShape4
  let skTree := deriveSkTreeSpec (bytesToList seed) compactShape4
  let skPrf := deriveSkPrfSpec (bytesToList seed) compactShape4
  csk.sk.master_seed = seed ∧
  csk.sk.shape = blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14 ∧
  bytesToList csk.sk.p = P ∧
  bytesToList csk.sk.sk_tree = skTree ∧
  bytesToList csk.sk.sk_prf = skPrf ∧
  bytesToList csk.vk = compactVkSpec (bytesToList seed) ∧
  bytesToList (csk.cache.val[0]'(by rw [csk.cache.property]; decide)) = List.replicate 16 0 ∧
  (∀ h u (hh1 : 7 ≤ h) (hh2 : h ≤ 14) (hu : u < 2 ^ (14 - h)),
    bytesToList (csk.cache.val[2 ^ (14 - h) + u]'(by
      have hp : csk.cache.val.length = 256 := csk.cache.property
      have hpow : 2 ^ (14 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 7)
      omega)) =
      htNodeSpec skTree P 2 0 14 h u)

/-- Helper: `htNodeSpec` expressed as `merkleNode` over WOTS public keys. -/
def htLeafFn (skTree P : List UInt8) (layer tree hl : Nat) (leaf : Nat) : List UInt8 :=
  wotsPkSpec skTree P layer (tree * 2 ^ hl + leaf)

def htNodeHash (P : List UInt8) (layer tree hl : Nat) (h u : Nat) (l r : List UInt8) : List UInt8 :=
  thash16 P (l ++ r) 32 (UInt64.ofNat (tHtNode layer tree hl h u))

theorem merkleNode_eq_htNodeSpec (skTree P : List UInt8) (layer tree hl : Nat) :
    ∀ h u, merkleNode (htLeafFn skTree P layer tree hl) (htNodeHash P layer tree hl) h u =
      htNodeSpec skTree P layer tree hl h u := by
  intro h
  induction h with
  | zero => intro u; rfl
  | succ m ih =>
    intro u
    change htNodeHash P layer tree hl (m + 1) u
      (merkleNode (htLeafFn skTree P layer tree hl) (htNodeHash P layer tree hl) m (2 * u))
      (merkleNode (htLeafFn skTree P layer tree hl) (htNodeHash P layer tree hl) m (2 * u + 1)) =
      htNodeSpec skTree P layer tree hl (m + 1) u
    rw [ih (2 * u), ih (2 * u + 1)]
    rfl

/-! ### 2. `merkle_push_cache` and `CompactSigningKey::from_seed_with` / `from_seed` -/

private theorem heap_slot_injective (h1 u1 h2 u2 : Nat)
    (hh1 : h1 ≤ 14) (hh2 : h2 ≤ 14) (hu1 : u1 < 2 ^ (14 - h1)) (hu2 : u2 < 2 ^ (14 - h2))
    (heq : 2 ^ (14 - h1) + u1 = 2 ^ (14 - h2) + u2) : h1 = h2 ∧ u1 = u2 := by
  by_cases hlt : 14 - h1 < 14 - h2
  · exfalso
    have hpow : 2 ^ (14 - h1) + 2 ^ (14 - h1) ≤ 2 ^ (14 - h2) := by
      have : 2 ^ (14 - h1) + 2 ^ (14 - h1) = 2 ^ ((14 - h1) + 1) := by rw [Nat.pow_succ]; omega
      rw [this]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · by_cases hgt : 14 - h2 < 14 - h1
    · exfalso
      have hpow : 2 ^ (14 - h2) + 2 ^ (14 - h2) ≤ 2 ^ (14 - h1) := by
        have : 2 ^ (14 - h2) + 2 ^ (14 - h2) = 2 ^ ((14 - h2) + 1) := by rw [Nat.pow_succ]; omega
        rw [this]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · have : h1 = h2 := by omega
      subst this; exact ⟨rfl, by omega⟩

theorem rust_merkle_push_cache_spec {T : Type _}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (skTree : List UInt8) (p : Array Std.U8 32#usize) (leaf : Std.Usize)
    (node_in : Array Std.U8 16#usize)
    (slots : Array (Array Std.U8 16#usize) 14#usize) (root : Array Std.U8 16#usize)
    (cache : Array (Array Std.U8 16#usize) 256#usize)
    (hleaf : leaf.val < 16384)
    (hnode : bytesToList node_in = htLeafFn skTree (bytesToList p) 2 0 14 leaf.val)
    (hslots : MerkleStackInv (htLeafFn skTree (bytesToList p) 2 0 14)
      (htNodeHash (bytesToList p) 2 0 14) 14#usize leaf.val slots)
    (hcache_pre : ∀ h u (hh1 : 7 ≤ h) (hh2 : h ≤ 14) (hu : u < 2 ^ (14 - h)),
      (u + 1) * 2 ^ h ≤ leaf.val →
      bytesToList (cache.val[2 ^ (14 - h) + u]'(by
        have hp : cache.val.length = 256 := cache.property
        have : 2 ^ (14 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 7)
        omega)) = htNodeSpec skTree (bytesToList p) 2 0 14 h u) :
    blincs.compact.merkle_push_cache S p slots root cache leaf node_in ⦃ res =>
      MerkleStackInv (htLeafFn skTree (bytesToList p) 2 0 14)
        (htNodeHash (bytesToList p) 2 0 14) 14#usize (leaf.val + 1) res.1 ∧
      (leaf.val + 1 = 16384 → bytesToList res.2.1 = htNodeSpec skTree (bytesToList p) 2 0 14 14 0) ∧
      res.2.2.val[0]'(by rw [res.2.2.property]; decide) = cache.val[0]'(by rw [cache.property]; decide) ∧
      (∀ h u (hh1 : 7 ≤ h) (hh2 : h ≤ 14) (hu : u < 2 ^ (14 - h)),
        (u + 1) * 2 ^ h ≤ leaf.val + 1 →
        bytesToList (res.2.2.val[2 ^ (14 - h) + u]'(by
          have hp : res.2.2.val.length = 256 := res.2.2.property
          have : 2 ^ (14 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 7)
          omega)) = htNodeSpec skTree (bytesToList p) 2 0 14 h u) ⦄ := by
  let lf := htLeafFn skTree (bytesToList p) 2 0 14
  let nh := htNodeHash (bytesToList p) 2 0 14
  unfold blincs.compact.merkle_push_cache blincs.compact.merkle_push_cache_loop
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have hmin : blincs.params.COMPACT_CACHE_MIN_H = 7#usize := by unfold blincs.params.COMPACT_CACHE_MIN_H; rfl
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hh : s.2.2.2.2.2.1.val ≤ 14),
      s.2.2.1.val[0]'(by rw [s.2.2.1.property]; decide) = cache.val[0]'(by rw [cache.property]; decide) ∧
      if s.2.2.2.2.2.2 then
        MerkleStackInv lf nh 14#usize (leaf.val + 1) s.1 ∧
        leaf.val + 1 < 16384 ∧
        (∀ h u (hh1 : 7 ≤ h) (hh2 : h ≤ 14) (hu : u < 2 ^ (14 - h)),
          (u + 1) * 2 ^ h ≤ leaf.val + 1 →
          bytesToList (s.2.2.1.val[2 ^ (14 - h) + u]'(by
            have hp : s.2.2.1.val.length = 256 := s.2.2.1.property
            have : 2 ^ (14 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 7)
            omega)) = htNodeSpec skTree (bytesToList p) 2 0 14 h u)
      else
        s.2.2.2.2.1.val = leaf.val / 2 ^ s.2.2.2.2.2.1.val ∧
        leaf.val % 2 ^ s.2.2.2.2.2.1.val = 2 ^ s.2.2.2.2.2.1.val - 1 ∧
        bytesToList s.2.2.2.1 = merkleNode lf nh s.2.2.2.2.2.1.val s.2.2.2.2.1.val ∧
        (s.2.2.2.2.2.1.val = 14 → bytesToList s.2.1 = merkleNode lf nh 14 0) ∧
        (∀ k (hk1 : s.2.2.2.2.2.1.val ≤ k) (hk2 : k < 14), (leaf.val / 2 ^ k) % 2 = 1 →
          bytesToList (s.1.val[k]'(by have := s.1.property; scalar_tac)) = merkleNode lf nh k (leaf.val / 2 ^ k - 1)) ∧
        (∀ h u (hh1 : 7 ≤ h) (hh2 : h ≤ 14) (hu : u < 2 ^ (14 - h)),
          (if h < s.2.2.2.2.2.1.val ∨ (s.2.2.2.2.2.1.val = 14 ∧ h = 14) then (u + 1) * 2 ^ h ≤ leaf.val + 1
           else (u + 1) * 2 ^ h ≤ leaf.val) →
          bytesToList (s.2.2.1.val[2 ^ (14 - h) + u]'(by
            have hp : s.2.2.1.val.length = 256 := s.2.2.1.property
            have : 2 ^ (14 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 7)
            omega)) = htNodeSpec skTree (bytesToList p) 2 0 14 h u))
    (measure := fun s => (14 - s.2.2.2.2.2.1.val) + (if s.2.2.2.2.2.2 then 0 else 1))
  · intro ⟨sl, rt, ca, nd, u, h, dn⟩ ⟨hh, hca0, hstate⟩
    dsimp only at hh hca0 hstate
    unfold blincs.compact.merkle_push_cache_loop.body
    step with vol_h2_spec as ⟨h2v, hh2v⟩
    by_cases hlt : h < h2v
    · simp only [hlt, ↓reduceIte]; have hhv : h.val < 14 := by have : h.val < h2v.val := hlt; omega
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hsl, hlt16, hca⟩
        apply wp_ok
        exact ⟨hsl, fun heq => by omega, hca0, hca⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hu, hlow, hnd, _, hsl_hi, hca⟩
        have hu_lt : u.val < 2 ^ (14 - h.val) := by
          have hpow : 2 ^ h.val * 2 ^ (14 - h.val) = 16384 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hu]; exact Nat.div_lt_of_lt_mul (by omega)
        -- Step 1: optionally store `node` into `cache[heap_slot(14, h, u)]` if `h >= 7`
        have hca1_spec :
            (if h >= blincs.params.COMPACT_CACHE_MIN_H then do
              let i1 ← blincs.params.heap_slot h2v h u
              Array.update ca i1 nd
             else ok ca) ⦃ ca1 =>
              ca1.val[0]'(by rw [ca1.property]; decide) = cache.val[0]'(by rw [cache.property]; decide) ∧
              ∀ h' u' (hh1' : 7 ≤ h') (hh2' : h' ≤ 14) (hu' : u' < 2 ^ (14 - h')),
                (if h' ≤ h.val then (u' + 1) * 2 ^ h' ≤ leaf.val + 1
                 else (u' + 1) * 2 ^ h' ≤ leaf.val) →
                bytesToList (ca1.val[2 ^ (14 - h') + u']'(by
                  have hp : ca1.val.length = 256 := ca1.property
                  have : 2 ^ (14 - h') ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h' ≤ 7)
                  omega)) = htNodeSpec skTree (bytesToList p) 2 0 14 h' u' ⦄ := by
          rw [hmin]
          by_cases hge : h >= 7#usize
          · simp only [hge, ↓reduceIte]; have hh7 : 7 ≤ h.val := hge
            step with rust_heap_slot_spec h2v h u (by omega) (by omega) (by rw [hh2v]; exact hu_lt) as ⟨slot, hslot⟩
            have hslot_lt : slot.val < 256 := by
              have : 2 ^ (14 - h.val) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h.val ≤ 7)
              rw [hslot, hh2v]; omega
            have hslot_pos : 0 < slot.val := by
              have : 0 < 2 ^ (14 - h.val) := Nat.pow_pos (by decide)
              rw [hslot, hh2v]; omega
            step as ⟨ca1, hca1⟩
            refine ⟨?_, ?_⟩
            · rw [hca1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : slot.val ≠ 0)]; exact hca0
            · intro h' u' hh1' hh2' hu' hcond
              by_cases hsame : 2 ^ (14 - h') + u' = slot.val
              · have ⟨heqh, hequ⟩ := heap_slot_injective h' u' h.val u.val hh2' (by omega) hu' hu_lt
                  (by rw [hsame, hslot, hh2v])
                subst heqh; subst hequ
                have hget : ca1.val[2 ^ (14 - h.val) + u.val]'(by
                    have hp : ca1.val.length = 256 := ca1.property
                    have : 2 ^ (14 - h.val) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h.val ≤ 7)
                    omega) = nd := by
                  simp only [hca1, Array.set_val_eq, hsame, List.getElem_set_self]
                rw [hget, hnd, merkleNode_eq_htNodeSpec]
              · rw [hca1]
                simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm hsame)]
                apply hca h' u' hh1' hh2' hu'
                by_cases hlt' : h' < h.val
                · simp only [hlt', true_or, ↓reduceIte]
                  simp only [show h' ≤ h.val by omega, ↓reduceIte] at hcond; exact hcond
                · by_cases heq' : h' = h.val
                  · subst heq'
                    simp only [show ¬ (h.val < h.val ∨ h.val = 14 ∧ h.val = 14) by omega, ↓reduceIte]
                    simp only [le_refl, ↓reduceIte] at hcond
                    have hne_u : u' ≠ leaf.val / 2 ^ h.val := by
                      intro hequ; apply hsame; rw [hslot, hh2v, hequ, hu]
                    exact ((merkle_visited_step leaf.val h.val u' hlow).mp hcond).resolve_right hne_u
                  · simp only [show ¬ (h' < h.val ∨ h.val = 14 ∧ h' = 14) by omega, ↓reduceIte]
                    simp only [show ¬ (h' ≤ h.val) by omega, ↓reduceIte] at hcond; exact hcond
          · simp only [hge, ↓reduceIte]; apply wp_ok
            have hhlt7 : h.val < 7 := by have : ¬ (7 ≤ h.val) := hge; omega
            refine ⟨hca0, fun h' u' hh1' hh2' hu' hcond => ?_⟩
            apply hca h' u' hh1' hh2' hu'
            simp only [show ¬ (h' < h.val ∨ h.val = 14 ∧ h' = 14) by omega, ↓reduceIte]
            simp only [show ¬ (h' ≤ h.val) by omega, ↓reduceIte] at hcond; exact hcond
        step with hca1_spec as ⟨ca1, hca1_0, hca1⟩
        step as ⟨par, _, hpar_bv⟩
        have hpar_val : par.val = u.val % 2 := by
          have h1 := congrArg BitVec.toNat hpar_bv
          rw [BitVec.toNat_and] at h1
          change par.val = u.val &&& 1 at h1
          rw [h1, Nat.and_one_is_mod]
        by_cases heven : par = 0#usize
        · simp only [heven, ↓reduceIte]
          have hu_even : (leaf.val / 2 ^ h.val) % 2 = 0 := by
            have : par.val = 0 := congrArg UScalar.val heven; omega
          step as ⟨sl1, hsl1⟩
          refine ⟨⟨by omega, hca1_0, ?_⟩, by simp only [↓reduceIte]; omega⟩
          simp only [↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · intro k hk hodd
            by_cases hkh : k = h.val
            · subst hkh
              rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_self, hnd]
              have hsucc := (merkle_carry_succ_div leaf.val h.val hlow).1
              rw [hsucc, show leaf.val / 2 ^ h.val + 1 - 1 = u.val by omega]
            · rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : h.val ≠ k)]
              by_cases hlt' : k < h.val
              · exfalso
                have hmod0 := (merkle_carry_succ_div leaf.val h.val hlow).2
                have hpow : 2 ^ h.val = 2 ^ k * 2 ^ (h.val - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
                have h2 : 2 ^ (h.val - k) = 2 * 2 ^ (h.val - k - 1) := by
                  rw [← Nat.pow_succ', show (h.val - k - 1).succ = h.val - k by omega]
                have hdvd : (2 ^ k * 2) ∣ (leaf.val + 1) := by
                  have hdv : 2 ^ h.val ∣ (leaf.val + 1) := Nat.dvd_of_mod_eq_zero hmod0
                  rw [hpow, h2, ← Nat.mul_assoc] at hdv
                  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hdv
                rcases hdvd with ⟨q, hq⟩
                have hposk : 0 < 2 ^ k := Nat.pow_pos (by decide)
                have hdiv2 : (leaf.val + 1) / 2 ^ k = 2 * q := by
                  rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ hposk]
                omega
              · have hsame := merkle_no_carry_hi leaf.val h.val k hlow hu_even (by omega)
                rw [hsame] at hodd ⊢
                exact hsl_hi k (by omega) hk hodd
          · by_contra hge
            have heq16 : leaf.val = 16383 := by omega
            have h16_odd : (16383 / 2 ^ h.val) % 2 = 1 := by
              have hcases : h.val = 0 ∨ h.val = 1 ∨ h.val = 2 ∨ h.val = 3 ∨ h.val = 4 ∨ h.val = 5 ∨
                h.val = 6 ∨ h.val = 7 ∨ h.val = 8 ∨ h.val = 9 ∨ h.val = 10 ∨ h.val = 11 ∨ h.val = 12 ∨ h.val = 13 := by omega
              rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
            rw [heq16] at hu_even; omega
          · intro h' u' hh1' hh2' hu' hle
            apply hca1 h' u' hh1' hh2' hu'
            by_cases hleh : h' ≤ h.val
            · simp only [hleh, ↓reduceIte]; exact hle
            · simp only [hleh, ↓reduceIte]
              exact merkle_not_visited_gt leaf.val h.val h' u' hlow hu_even (by omega) hle
        · simp only [heven, ↓reduceIte]
          have hu_odd : (leaf.val / 2 ^ h.val) % 2 = 1 := by
            have : par.val ≠ 0 := fun h0 => heven (UScalar.eq_of_val_eq h0); omega
          step as ⟨left_nd, hleft_nd⟩
          have hleft_spec : bytesToList left_nd = merkleNode lf nh h.val (u.val - 1) := by
            rw [hleft_nd, hu]; exact hsl_hi h.val (le_refl _) hhv hu_odd
          step with rust_pack_pair16_spec left_nd nd as ⟨pair, hpair⟩
          step as ⟨pu, hpu⟩
          have hpu_val : pu.val = u.val / 2 := by
            have : pu.val = u.val >>> 1 := hpu
            rw [Nat.shiftRight_eq_div_pow] at this; simpa using this
          step as ⟨ph, hph⟩
          step as ⟨hl8, hhl8⟩; step as ⟨ph8, hph8⟩; step as ⟨pu64, hpu64⟩
          have hhl8_v : hl8.val = 14 := by rw [hhl8, ucast_u8_val _ (by omega), hh2v]
          have hph8_v : ph8.val = h.val + 1 := by rw [hph8, ucast_u8_val _ (by omega)]; omega
          have hpu64_v : pu64.val = pu.val := by
            rw [hpu64, ucast_u64_val _ (by
              have : 2 ^ (14 - h.val) ≤ 16384 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h.val ≤ 14)
              omega)]
          have hpu_bound : pu64.val < 2 ^ (hl8.val - ph8.val) := by
            rw [hpu64_v, hpu_val, hhl8_v, hph8_v]
            have : 2 ^ (14 - h.val) = 2 * 2 ^ (14 - (h.val + 1)) := by
              rw [← Nat.pow_succ', show (14 - (h.val + 1)).succ = 14 - h.val by omega]
            omega
          have hq_bound : (0#u64).val * 2 ^ hl8.val + (2 ^ (hl8.val - ph8.val) + pu64.val) < 2 ^ 46 := by
            have h0z : (0#u64).val = 0 := rfl
            have hle : 2 ^ (hl8.val - ph8.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            rw [h0z]; omega
          rw [t_ht_node_bridge]
          step with BlincsShapeProof.rust_shape_t_ht_node_spec 2#u8 0#u64 hl8 ph8 pu64
            (by decide) (by omega) (by omega) (by omega) hpu_bound hq_bound as ⟨ctr, _, hctr⟩
          have hth32 : S.VerifyBackendInst.thash16_in32 p pair ctr ⦃ nd1 =>
              bytesToList nd1 = thash16 (bytesToList p) (bytesToList pair) 32 (u64ToUInt64 ctr) ⦄ :=
            hS.verify_sound.thash16_in32_spec p pair ctr
          step with hth32 as ⟨nd1, hnd1⟩
          have hnd1_spec : bytesToList nd1 = merkleNode lf nh (h.val + 1) pu.val := by
            have hctr_u : u64ToUInt64 ctr = UInt64.ofNat (tHtNode 2 0 14 (h.val + 1) pu.val) := by
              rw [u64ToUInt64_eq_ofNat, hctr, hhl8_v, hph8_v, hpu64_v]
            rw [hnd1, hpair, hleft_spec, hnd, hctr_u]
            change thash16 (bytesToList p) (merkleNode lf nh h.val (u.val - 1) ++ merkleNode lf nh h.val u.val) 32
              (UInt64.ofNat (tHtNode 2 0 14 (h.val + 1) pu.val)) = merkleNode lf nh (h.val + 1) pu.val
            rw [show u.val - 1 = 2 * pu.val by omega, show u.val = 2 * pu.val + 1 by omega]; rfl
          have hlow1 : leaf.val % 2 ^ (h.val + 1) = 2 ^ (h.val + 1) - 1 :=
            merkle_carry_step_mod leaf.val h.val hlow hu_odd
          have hpu_div : pu.val = leaf.val / 2 ^ (h.val + 1) := by
            rw [hpu_val, hu, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          by_cases htop : ph = h2v
          · simp only [htop, ↓reduceIte]
            have hh13 : h.val = 13 := by have : ph.val = h2v.val := congrArg UScalar.val htop; omega
            have hpu0 : pu.val = 0 := by rw [hpu_div, hh13]; exact Nat.div_eq_of_lt hleaf
            step with rust_heap_slot_spec h2v h2v pu (by omega) (by omega) (by rw [hh2v]; omega) as ⟨rslot, hrslot⟩
            have hrslot_1 : rslot.val = 1 := by rw [hrslot, hh2v, hpu0]; decide
            step as ⟨ca2, hca2⟩
            refine ⟨⟨by omega, ?_, ?_⟩, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
            · rw [hca2]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : rslot.val ≠ 0)]; exact hca1_0
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨by rw [hh2v, show 14 = h.val + 1 by omega]; exact hpu_div,
                by rw [hh2v, show 14 = h.val + 1 by omega]; exact hlow1,
                by rw [hh2v, show 14 = h.val + 1 by omega]; exact hnd1_spec,
                fun _ => by rw [hnd1_spec, hh13, hpu0], fun k hk1 hk2 => by omega, ?_⟩
              intro h' u' hh1' hh2' hu' hcond
              by_cases h14 : h' = 14
              · subst h14
                have hu0 : u' = 0 := by omega
                subst hu0
                have hget : ca2.val[2 ^ (14 - 14) + 0]'(by have hp : ca2.val.length = 256 := ca2.property; omega) = nd1 := by
                  simp only [hca2, Array.set_val_eq, show 2 ^ (14 - 14) + 0 = rslot.val by omega, List.getElem_set_self]
                rw [hget, hnd1_spec, hh13, hpu0, show (13 : Nat) + 1 = 14 by decide, merkleNode_eq_htNodeSpec]
              · have hne_r : 2 ^ (14 - h') + u' ≠ rslot.val := by
                  have h2ge : 2 ≤ 2 ^ (14 - h') := by
                    have : 2 ^ 1 ≤ 2 ^ (14 - h') := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 14 - h')
                    simpa using this
                  omega
                rw [hca2]; simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm hne_r)]
                apply hca1 h' u' hh1' hh2' hu'
                simp only [show h' ≤ h.val by omega, ↓reduceIte]
                have hlt14 : h' < h2v.val := by omega
                simp only [hlt14, true_or, ↓reduceIte] at hcond; exact hcond
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh_lt13 : ph.val < 14 := by
              have : ph.val ≠ h2v.val := fun hc => htop (UScalar.eq_of_val_eq hc); omega
            refine ⟨⟨by omega, hca1_0, ?_⟩, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [hph]; exact hpu_div, by rw [hph]; exact hlow1, by rw [hph]; exact hnd1_spec,
              fun hc => by omega, fun k hk1 hk2 => hsl_hi k (by omega) hk2, ?_⟩
            intro h' u' hh1' hh2' hu' hcond
            apply hca1 h' u' hh1' hh2' hu'
            by_cases hleh : h' ≤ h.val
            · simp only [hleh, ↓reduceIte]
              simp only [show h' < ph.val ∨ ph.val = 14 ∧ h' = 14 by omega, ↓reduceIte] at hcond; exact hcond
            · simp only [hleh, ↓reduceIte]
              simp only [show ¬ (h' < ph.val ∨ ph.val = 14 ∧ h' = 14) by omega, ↓reduceIte] at hcond; exact hcond
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hh14 : h.val = 14 := by have : ¬ (h.val < h2v.val) := hlt; omega
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate
        rcases hstate with ⟨hsl, hlt16, hca⟩
        exact ⟨hsl, fun heq => by omega, hca0, hca⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate
        rcases hstate with ⟨hu, hlow, hnd, hrt, _, hca⟩
        have h16383 : leaf.val = 16383 := by rw [hh14] at hlow; omega
        refine ⟨?_, fun _ => by rw [hrt hh14, merkleNode_eq_htNodeSpec], hca0, ?_⟩
        · intro k hk hodd; exfalso; rw [h16383] at hodd
          have h14v : (14#usize).val = 14 := rfl
          have h16384 : (2 : Nat) ^ 14 = 16384 := by decide
          have hpow : 2 ^ k * 2 ^ (14 - k) = 16384 := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : k ≤ 14), h16384]
          have h2 : 2 ^ (14 - k) = 2 * 2 ^ (14 - k - 1) := by
            rw [← Nat.pow_succ', show (14 - k - 1).succ = 14 - k by omega]
          have hd : 16384 / 2 ^ k = 2 * 2 ^ (14 - k - 1) := by
            have : 16384 = 2 ^ k * (2 * 2 ^ (14 - k - 1)) := by rw [← h2, hpow]
            rw [this, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
          rw [show 16383 + 1 = 16384 by decide, hd] at hodd; omega
        · intro h' u' hh1' hh2' hu' hle
          apply hca h' u' hh1' hh2' hu'
          simp only [show h' < h.val ∨ h.val = 14 ∧ h' = 14 by omega, ↓reduceIte]; exact hle
  · refine ⟨by scalar_tac, rfl, ?_⟩
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0z : (0#usize).val = 0 := rfl
    refine ⟨by rw [h0z]; simp, by rw [h0z]; exact Nat.mod_one _, by rw [h0z]; exact hnode, fun hc => by rw [h0z] at hc; omega,
      fun k _ hk => hslots k hk, fun h' u' hh1' hh2' hu' hcond => ?_⟩
    rw [h0z] at hcond
    simp only [Nat.not_lt_zero, show ¬ (0 = 14 ∧ h' = 14) by omega, false_or, ↓reduceIte] at hcond
    exact hcache_pre h' u' hh1' hh2' hu' hcond

theorem rust_compact_from_seed_with_spec {T : Type _}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (seed : Array Std.U8 32#usize) :
    blincs.compact.CompactSigningKey.from_seed_with S seed ⦃ csk => CompactKeyValid seed csk ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_seed_with
    blincs.params.SecretKey.public_seed
    blincs.blincs_verify.shape.Shape.to_bytes
  have hmax := usize_max_ge
  have hvol_false : blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.has_e_hi = false := by
    unfold blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14; rfl
  step with rust_secret_key_derive_with_spec S hS seed blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14 hvol_false
    as ⟨sk, hsk_seed, hsk_sh, hsk_p, hsk_tree, hsk_prf⟩
  have hraw : bytesToList blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw = compactShape4 := by
    unfold blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14 compactShape4 bytesToList; decide
  rw [hraw] at hsk_p hsk_tree hsk_prf
  have hloop :
      blincs.compact.CompactSigningKey.from_seed_with_loop S sk sk.p
        (Array.repeat 256#usize (Array.repeat 16#usize 0#u8))
        (Array.repeat 14#usize (Array.repeat 16#usize 0#u8))
        (Array.repeat 16#usize 0#u8) 0#usize ⦃ res =>
          bytesToList res.2 = htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 2 0 14 14 0 ∧
          bytesToList (res.1.val[0]'(by rw [res.1.property]; decide)) = List.replicate 16 0 ∧
          (∀ h u (hh1 : 7 ≤ h) (hh2 : h ≤ 14) (hu : u < 2 ^ (14 - h)),
            bytesToList (res.1.val[2 ^ (14 - h) + u]'(by
              have hp : res.1.val.length = 256 := res.1.property
              have : 2 ^ (14 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 7)
              omega)) = htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 2 0 14 h u) ⦄ := by
    unfold blincs.compact.CompactSigningKey.from_seed_with_loop
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hl : s.2.2.2.val ≤ 16384),
        MerkleStackInv (htLeafFn (bytesToList sk.sk_tree) (bytesToList sk.p) 2 0 14)
          (htNodeHash (bytesToList sk.p) 2 0 14) 14#usize s.2.2.2.val s.2.1 ∧
        (s.2.2.2.val = 16384 → bytesToList s.2.2.1 = htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 2 0 14 14 0) ∧
        bytesToList (s.1.val[0]'(by rw [s.1.property]; decide)) = List.replicate 16 0 ∧
        (∀ h u (hh1 : 7 ≤ h) (hh2 : h ≤ 14) (hu : u < 2 ^ (14 - h)),
          (u + 1) * 2 ^ h ≤ s.2.2.2.val →
          bytesToList (s.1.val[2 ^ (14 - h) + u]'(by
            have hp : s.1.val.length = 256 := s.1.property
            have : 2 ^ (14 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 7)
            omega)) = htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 2 0 14 h u))
      (measure := fun s => 16384 - s.2.2.2.val)
    · intro ⟨ca, sl, rt, leaf⟩ ⟨hl, hsl, hrt, hca0, hca⟩
      dsimp only at hl hsl hrt hca0 hca
      unfold blincs.compact.CompactSigningKey.from_seed_with_loop.body
      step with vol_l2_leaves_spec as ⟨lim, hlim⟩
      by_cases hlt : leaf < lim
      · simp only [hlt, ↓reduceIte]; have hlv : leaf.val < 16384 := by have : leaf.val < lim.val := hlt; omega
        step as ⟨leaf64, hleaf64⟩
        have hl64_v : leaf64.val = leaf.val := by rw [hleaf64]; scalar_tac
        step with rust_wots_pk_single_with_spec S hS sk 2#u8 leaf64 (by decide) (by omega) as ⟨wpk, hwpk⟩
        have hwpk' : bytesToList wpk = htLeafFn (bytesToList sk.sk_tree) (bytesToList sk.p) 2 0 14 leaf.val := by
          unfold htLeafFn; simp only [Nat.zero_mul, Nat.zero_add]; rw [hwpk, hl64_v]
        step with rust_merkle_push_cache_spec S hS (bytesToList sk.sk_tree) sk.p leaf wpk sl rt ca hlv hwpk' hsl hca
          as ⟨sl1, rt1, ca1, hsl1, hrt1, hca1_0, hca1⟩
        step as ⟨leaf1, hleaf1⟩
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
        · rw [hleaf1]; exact hsl1
        · intro h16; exact hrt1 (by omega)
        · rw [hca1_0]; exact hca0
        · intro h u hh1 hh2 hu hle; exact hca1 h u hh1 hh2 hu (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have heq16 : leaf.val = 16384 := by have : ¬ (leaf.val < lim.val) := hlt; omega
        refine ⟨hrt heq16, hca0, fun h u hh1 hh2 hu => hca h u hh1 hh2 hu ?_⟩
        have hpow : 2 ^ h * 2 ^ (14 - h) = 16384 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hmul : (u + 1) * 2 ^ h ≤ 2 ^ (14 - h) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_comm (2 ^ (14 - h))] at hmul; omega
    · refine ⟨by scalar_tac, fun _ _ hodd => by simp at hodd, fun hc => by scalar_tac, ?_, fun h u hh1 _ _ hle => ?_⟩
      · rw [array_repeat_getElem (n := 256#usize) (Array.repeat 16#usize 0#u8) 0 (by decide)]
        apply List.ext_getElem
        · simp [bytesToList]
        · intro k hk1 _
          have hk16 : k < 16 := by simp [bytesToList] at hk1; exact hk1
          simp only [bytesToList, List.getElem_map, List.getElem_replicate]
          rw [array_repeat_getElem (n := 16#usize) 0#u8 k hk16]; rfl
      · dsimp only at hle
        have h0z : (0#usize).val = 0 := rfl
        have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
        have : 1 * 2 ^ h ≤ (u + 1) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
        omega
  step with hloop as ⟨cache1, root1, hroot1, hcache0, hcache1⟩
  rw [compute_vk_with_bridge]
  step with BlincsEndToEndProof.rust_compute_vk_with_spec (toFlagBackend S.VerifyBackendInst) hS.verify_sound
    sk.p root1 blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw as ⟨vk, hvk⟩
  refine ⟨hsk_seed, hsk_sh, hsk_p, hsk_tree, hsk_prf, ?_, hcache0, ?_⟩
  · rw [hvk, hroot1, hraw, hsk_p, hsk_tree]; rfl
  · intro h u hh1 hh2 hu
    rw [hcache1 h u hh1 hh2 hu, hsk_p, hsk_tree]

theorem rust_compact_from_seed_spec [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (seed : Array Std.U8 32#usize) :
    blincs.compact.CompactSigningKey.from_seed seed ⦃ csk => CompactKeyValid seed csk ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_seed
  exact rust_compact_from_seed_with_spec _ (rust_servil_sign_backend_sound hCore) seed

/-! ### 3. `verifying_key`, `cache_bytes`, and C1 Cache Load Gate `from_seed_and_cache_with` -/

theorem rust_compact_verifying_key_spec (csk : blincs.compact.CompactSigningKey) :
    blincs.compact.CompactSigningKey.verifying_key csk ⦃ vk => vk = csk.vk ⦄ := by
  unfold blincs.compact.CompactSigningKey.verifying_key blincs.blincs_verify.VerifyingKey.from_bytes
  apply wp_ok; rfl

theorem rust_compact_cache_bytes_spec (csk : blincs.compact.CompactSigningKey) :
    blincs.compact.CompactSigningKey.cache_bytes csk ⦃ raw =>
      ∀ slot (hs : slot < 256) k (hk : k < 16),
        raw.val[slot * 16 + k]'(by have hp : raw.val.length = 4096 := raw.property; omega) =
          (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val[k]'(by
            have hp : (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val.length = 16 :=
              (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).property
            omega) ⦄ := by
  unfold blincs.compact.CompactSigningKey.cache_bytes blincs.compact.CompactSigningKey.cache_bytes_loop
  have hmax := usize_max_ge
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hs : s.2.val ≤ 256),
      ∀ slot (hsl : slot < s.2.val) k (hk : k < 16),
        s.1.val[slot * 16 + k]'(by have hp : s.1.val.length = 4096 := s.1.property; omega) =
          (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val[k]'(by
            have hp : (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val.length = 16 :=
              (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).property
            omega))
    (measure := fun s => 256 - s.2.val)
  · intro ⟨cur, slot⟩ ⟨hs, hinv⟩
    dsimp only at hs hinv
    unfold blincs.compact.CompactSigningKey.cache_bytes_loop.body
    step with compact_cache_slots_spec as ⟨lim, hlim⟩
    by_cases hlt : slot < lim
    · simp only [hlt, ↓reduceIte, hN]; have hsv : slot.val < 256 := by have : slot.val < lim.val := hlt; omega
      step as ⟨sl, back, hsl_val, hback⟩
      step as ⟨off, hoff⟩
      step as ⟨nd, hnd⟩
      have hcur_len : cur.val.length = 4096 := cur.property
      have hbound : off.val + 16 ≤ sl.val.length := by rw [hsl_val, hcur_len]; omega
      step with rust_write_node16_spec sl off nd hbound as ⟨sl1, hlen1, hwr1, hfr1⟩
      step as ⟨slot1, hslot1⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro s hs_lt k hk
      have hback_val : (back sl1).val = sl1.val := by
        rw [hback]; exact Array.from_slice_val cur sl1 (by rw [hlen1, hsl_val, cur.property])
      by_cases hss : s = slot.val
      · subst hss
        have h1 := hwr1 k hk
        simp only [hback_val, show slot.val * 16 + k = off.val + k by omega, h1, hnd]
      · have hdisj : s * 16 + k < off.val ∨ off.val + 16 ≤ s * 16 + k := by
          by_cases hlt' : s < slot.val <;> omega
        have h1 := hfr1 (s * 16 + k) (by rw [hsl_val, hcur_len]; omega) hdisj
        simp only [hback_val, h1, hsl_val]
        exact hinv s (by omega) k hk
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have h256 : slot.val = 256 := by have : ¬ (slot.val < lim.val) := hlt; omega
      intro s hs_lt k hk; exact hinv s (by omega) k hk
  · exact ⟨by scalar_tac, fun _ hs => by scalar_tac⟩

/-- Complete well-formedness predicate for a 4 KiB `CompactSigningKey` cache buffer:
    canonical zero unused slot 0 AND all 127 internal upper-tree parent-child Merkle links (`h = 8..=14`). -/
def CompactCacheWellFormed (P cb : List UInt8) : Prop :=
  cb.take 16 = List.replicate 16 0 ∧
  ∀ h u, 8 ≤ h → h ≤ 14 → u < 2 ^ (14 - h) →
    let ps := 2 ^ (14 - h) + u
    (cb.drop (ps * 16)).take 16 =
      thash16 P ((cb.drop (2 * ps * 16)).take 16 ++ (cb.drop ((2 * ps + 1) * 16)).take 16)
        32 (UInt64.ofNat (tHtNode 2 0 14 h u))

theorem rust_compact_from_seed_and_cache_with_spec {T : Type _}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (seed : Array Std.U8 32#usize) (vk : blincs.blincs_verify.VerifyingKey)
    (cache_bytes : Array Std.U8 4096#usize) :
    blincs.compact.CompactSigningKey.from_seed_and_cache_with S seed vk cache_bytes ⦃ res =>
      let P := derivePSpec (bytesToList seed) compactShape4
      let rootBytes := ((bytesToList cache_bytes).drop 16).take 16
      let expectedVk := vkCommit24 P rootBytes compactShape4
      match res with
      | .Ok csk =>
        CompactCacheWellFormed P (bytesToList cache_bytes) ∧
        expectedVk = bytesToList vk ∧
        csk.sk.master_seed = seed ∧
        csk.sk.shape = blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14 ∧
        bytesToList csk.sk.p = P ∧
        bytesToList csk.sk.sk_tree = deriveSkTreeSpec (bytesToList seed) compactShape4 ∧
        bytesToList csk.sk.sk_prf = deriveSkPrfSpec (bytesToList seed) compactShape4 ∧
        bytesToList csk.vk = bytesToList vk ∧
        (∀ slot (hs : slot < 256) k (hk : k < 16),
          (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val[k]'(by
            have hp : (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val.length = 16 :=
              (csk.cache.val[slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).property
            omega) =
          cache_bytes.val[slot * 16 + k]'(by have hp : cache_bytes.val.length = 4096 := cache_bytes.property; omega))
      | .Err () => ¬ (CompactCacheWellFormed P (bytesToList cache_bytes) ∧ expectedVk = bytesToList vk) ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with
    blincs.params.SecretKey.public_seed
    blincs.blincs_verify.shape.Shape.to_bytes
    blincs.blincs_verify.VerifyingKey.as_bytes
  have hmax := usize_max_ge
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  have hvol_false : blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.has_e_hi = false := by
    unfold blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14; rfl
  have hcb_len : cache_bytes.val.length = 4096 := cache_bytes.property
  step with rust_secret_key_derive_with_spec S hS seed blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14 hvol_false
    as ⟨sk, hsk_seed, hsk_sh, hsk_p, hsk_tree, hsk_prf⟩
  have hraw : bytesToList blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw = compactShape4 := by
    unfold blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14 compactShape4 bytesToList; decide
  rw [hraw] at hsk_p hsk_tree hsk_prf
  have hloop0 :
      blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop0 cache_bytes
        (Array.repeat 256#usize (Array.repeat 16#usize 0#u8)) 0#usize ⦃ ca =>
          ∀ slot (hs : slot < 256) k (hk : k < 16),
            (ca.val[slot]'(by have hp : ca.val.length = 256 := ca.property; omega)).val[k]'(by
              have hp : (ca.val[slot]'(by have hp : ca.val.length = 256 := ca.property; omega)).val.length = 16 :=
                (ca.val[slot]'(by have hp : ca.val.length = 256 := ca.property; omega)).property
              omega) =
            cache_bytes.val[slot * 16 + k]'(by omega) ⦄ := by
    unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hs : s.2.val ≤ 256),
        ∀ slot (hsl : slot < s.2.val) k (hk : k < 16),
          (s.1.val[slot]'(by have hp : s.1.val.length = 256 := s.1.property; omega)).val[k]'(by
            have hp : (s.1.val[slot]'(by have hp : s.1.val.length = 256 := s.1.property; omega)).val.length = 16 :=
              (s.1.val[slot]'(by have hp : s.1.val.length = 256 := s.1.property; omega)).property
            omega) =
          cache_bytes.val[slot * 16 + k]'(by omega))
      (measure := fun s => 256 - s.2.val)
    · intro ⟨ca, slot⟩ ⟨hs, hinv⟩
      dsimp only at hs hinv
      unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop0.body
      step with compact_cache_slots_spec as ⟨lim, hlim⟩
      by_cases hlt : slot < lim
      · simp only [hlt, ↓reduceIte, hN]; have hsv : slot.val < 256 := by have : slot.val < lim.val := hlt; omega
        step as ⟨base, hbase⟩
        have hinner :
            blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop0_loop0 cache_bytes ca slot base 0#usize ⦃ ca1 =>
              (∀ k (hk : k < 16),
                (ca1.val[slot.val]'(by have hp : ca1.val.length = 256 := ca1.property; omega)).val[k]'(by
                  have hp : (ca1.val[slot.val]'(by have hp : ca1.val.length = 256 := ca1.property; omega)).val.length = 16 :=
                    (ca1.val[slot.val]'(by have hp : ca1.val.length = 256 := ca1.property; omega)).property
                  omega) =
                cache_bytes.val[slot.val * 16 + k]'(by omega)) ∧
              (∀ s (hsl : s < slot.val) k (hk : k < 16),
                (ca1.val[s]'(by have hp : ca1.val.length = 256 := ca1.property; omega)).val[k]'(by
                  have hp : (ca1.val[s]'(by have hp : ca1.val.length = 256 := ca1.property; omega)).val.length = 16 :=
                    (ca1.val[s]'(by have hp : ca1.val.length = 256 := ca1.property; omega)).property
                  omega) =
                cache_bytes.val[s * 16 + k]'(by omega)) ⦄ := by
          unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop0_loop0
          apply loop.spec_decr_nat
            (inv := fun r => ∃ (hk : r.2.val ≤ 16),
              (∀ k (hklt : k < r.2.val),
                (r.1.val[slot.val]'(by have hp : r.1.val.length = 256 := r.1.property; omega)).val[k]'(by
                  have hp : (r.1.val[slot.val]'(by have hp : r.1.val.length = 256 := r.1.property; omega)).val.length = 16 :=
                    (r.1.val[slot.val]'(by have hp : r.1.val.length = 256 := r.1.property; omega)).property
                  omega) =
                cache_bytes.val[slot.val * 16 + k]'(by omega)) ∧
              (∀ s (hsl : s < slot.val) k (hklt : k < 16),
                (r.1.val[s]'(by have hp : r.1.val.length = 256 := r.1.property; omega)).val[k]'(by
                  have hp : (r.1.val[s]'(by have hp : r.1.val.length = 256 := r.1.property; omega)).val.length = 16 :=
                    (r.1.val[s]'(by have hp : r.1.val.length = 256 := r.1.property; omega)).property
                  omega) =
                cache_bytes.val[s * 16 + k]'(by omega)))
            (measure := fun r => 16 - r.2.val)
          · intro ⟨c1, k⟩ ⟨hk, hc_cur, hc_prev⟩
            dsimp only at hk hc_cur hc_prev
            unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop0_loop0.body
            rw [hN]
            by_cases hltk : k < 16#usize
            · simp only [hltk, ↓reduceIte]; have hkv : k.val < 16 := hltk
              step as ⟨idx, hidx⟩
              step as ⟨b, hb⟩
              step as ⟨row, rback, hrow, hrback⟩
              step as ⟨row1, hrow1⟩
              step as ⟨k1, hk1⟩
              refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
              · intro j hj
                rw [hrback]
                simp only [Array.set_val_eq, List.getElem_set_self, hrow1]
                by_cases hjk : j = k.val
                · subst hjk; simp only [List.getElem_set_self, hb, show idx.val = slot.val * 16 + k.val by omega]
                · simp only [List.getElem_set_ne (Ne.symm hjk), hrow]; exact hc_cur j (by omega)
              · intro s hsl j hj
                rw [hrback]
                simp only [Array.set_val_eq, List.getElem_set_ne (by omega : slot.val ≠ s)]
                exact hc_prev s hsl j hj
            · simp only [hltk, ↓reduceIte]; apply wp_ok
              have hk16 : k.val = 16 := by scalar_tac
              exact ⟨fun j hj => hc_cur j (by omega), hc_prev⟩
          · exact ⟨by scalar_tac, fun _ hk => by scalar_tac, hinv⟩
        step with hinner as ⟨ca1, hca1_cur, hca1_prev⟩
        step as ⟨slot1, hslot1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro s hsl k hk
        by_cases hss : s = slot.val
        · subst hss; exact hca1_cur k hk
        · exact hca1_prev s (by omega) k hk
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have h256 : slot.val = 256 := by have : ¬ (slot.val < lim.val) := hlt; omega
        intro s hsl k hk; exact hinv s (by omega) k hk
    · exact ⟨by scalar_tac, fun _ hs => by scalar_tac⟩
  step with hloop0 as ⟨cache1, hcache1⟩
  have hslot_bytes : ∀ slot (hs : slot < 256),
      bytesToList (cache1.val[slot]'(by rw [cache1.property]; exact hs)) =
        ((bytesToList cache_bytes).drop (slot * 16)).take 16 := by
    intro slot hs
    apply List.ext_getElem
    · simp [bytesToList, (cache1.val[slot]'(by rw [cache1.property]; exact hs)).property, hcb_len]; omega
    · intro k h1 h2
      have hk : k < 16 := by simp [bytesToList, (cache1.val[slot]'(by rw [cache1.property]; exact hs)).property] at h1; exact h1
      simp only [bytesToList, List.getElem_map, List.getElem_take, List.getElem_drop]
      rw [hcache1 slot hs k hk]
  have hzeros_bytes : bytesToList (Array.repeat 16#usize 0#u8) = List.replicate 16 0 := by
    apply List.ext_getElem
    · simp [bytesToList, Array.repeat]
    · intro k hk1 _; simp [bytesToList, Array.repeat, u8ToUInt8]
  step as ⟨a0, ha0⟩
  step with hS.ct_eq_16_spec a0 (Array.repeat 16#usize 0#u8) as ⟨ok0, hok0⟩
  have hok0_iff : ok0 = true ↔ (bytesToList cache_bytes).take 16 = List.replicate 16 0 := by
    rw [hok0, beq_iff_eq, ha0, hzeros_bytes]
    simpa only [Nat.zero_mul, List.drop_zero] using Iff.rfl.trans (by rw [hslot_bytes 0 (by decide)]; simp)
  have hmin7 : blincs.params.COMPACT_CACHE_MIN_H = 7#usize := by unfold blincs.params.COMPACT_CACHE_MIN_H; rfl
  rw [hmin7]
  step as ⟨hstart, hhstart⟩
  have hnb := usize_numBits_ge32
  have hloop1 :
      blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop1 S cache1 ok0 sk.p hstart ⦃ ok2 =>
        ok2 = true ↔ CompactCacheWellFormed (derivePSpec (bytesToList seed) compactShape4) (bytesToList cache_bytes) ⦄ := by
    unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop1
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hh1 : 8 ≤ s.2.val) (hh2 : s.2.val ≤ 15),
        s.1 = true ↔
          ((bytesToList cache_bytes).take 16 = List.replicate 16 0 ∧
           ∀ h' u', 8 ≤ h' → h' < s.2.val → u' < 2 ^ (14 - h') →
             let ps := 2 ^ (14 - h') + u'
             ((bytesToList cache_bytes).drop (ps * 16)).take 16 =
               thash16 (derivePSpec (bytesToList seed) compactShape4)
                 (((bytesToList cache_bytes).drop (2 * ps * 16)).take 16 ++
                  ((bytesToList cache_bytes).drop ((2 * ps + 1) * 16)).take 16)
                 32 (UInt64.ofNat (tHtNode 2 0 14 h' u'))))
      (measure := fun s => 15 - s.2.val)
    · intro ⟨okc, h⟩ ⟨hh1, hh2, hokc⟩
      dsimp only at hh1 hh2 hokc
      unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop1.body
      step with vol_h2_spec as ⟨vh2, hvh2⟩
      by_cases hle : h <= vh2
      · simp only [hle, ↓reduceIte]; have hhv : h.val ≤ 14 := by have : h.val ≤ vh2.val := hle; omega
        cases okc with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok
          have hnot : ¬ ((bytesToList cache_bytes).take 16 = List.replicate 16 0 ∧
              ∀ h' u', 8 ≤ h' → h' < h.val → u' < 2 ^ (14 - h') →
                let ps := 2 ^ (14 - h') + u'
                ((bytesToList cache_bytes).drop (ps * 16)).take 16 =
                  thash16 (derivePSpec (bytesToList seed) compactShape4)
                    (((bytesToList cache_bytes).drop (2 * ps * 16)).take 16 ++
                     ((bytesToList cache_bytes).drop ((2 * ps + 1) * 16)).take 16)
                    32 (UInt64.ofNat (tHtNode 2 0 14 h' u'))) := fun hc => by
            have := hokc.mpr hc; cases this
          constructor
          · intro hc; cases hc
          · intro ⟨hz, hall⟩; exact False.elim (hnot ⟨hz, fun h' u' h1 h2 hu => hall h' u' h1 (by omega) hu⟩)
        | true =>
          simp only [↓reduceIte]
          have hprev := hokc.mp rfl
          step as ⟨sh, hsh⟩
          step as ⟨cnt, hcnt, _⟩
          have hcnt_v : cnt.val = 2 ^ (14 - h.val) := by
            have h1 : cnt.val = (1 <<< sh.val) % Usize.size := hcnt
            rw [Nat.shiftLeft_eq, Nat.one_mul, show sh.val = 14 - h.val by omega] at h1
            have hle64 : 2 ^ (14 - h.val) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h.val ≤ 6)
            have hlt : 2 ^ (14 - h.val) < Usize.size := by scalar_tac
            rw [h1, Nat.mod_eq_of_lt hlt]
          have hinner :
              blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop1_loop0 S vh2 cache1 true sk.p h cnt 0#usize ⦃ ok_u =>
                ok_u = true ↔
                  ∀ u', u' < 2 ^ (14 - h.val) →
                    let ps := 2 ^ (14 - h.val) + u'
                    ((bytesToList cache_bytes).drop (ps * 16)).take 16 =
                      thash16 (derivePSpec (bytesToList seed) compactShape4)
                        (((bytesToList cache_bytes).drop (2 * ps * 16)).take 16 ++
                         ((bytesToList cache_bytes).drop ((2 * ps + 1) * 16)).take 16)
                        32 (UInt64.ofNat (tHtNode 2 0 14 h.val u')) ⦄ := by
            unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop1_loop0
            apply loop.spec_decr_nat
              (inv := fun s1 => ∃ (hu : s1.2.val ≤ 2 ^ (14 - h.val)),
                s1.1 = true ↔
                  ∀ u', u' < s1.2.val →
                    let ps := 2 ^ (14 - h.val) + u'
                    ((bytesToList cache_bytes).drop (ps * 16)).take 16 =
                      thash16 (derivePSpec (bytesToList seed) compactShape4)
                        (((bytesToList cache_bytes).drop (2 * ps * 16)).take 16 ++
                         ((bytesToList cache_bytes).drop ((2 * ps + 1) * 16)).take 16)
                        32 (UInt64.ofNat (tHtNode 2 0 14 h.val u')))
              (measure := fun s1 => 2 ^ (14 - h.val) - s1.2.val)
            · intro ⟨oku, u⟩ ⟨hu, hoku⟩
              dsimp only at hu hoku
              unfold blincs.compact.CompactSigningKey.from_seed_and_cache_with_loop1_loop0.body
              by_cases hltu : u < cnt
              · simp only [hltu, ↓reduceIte]; have huv : u.val < 2 ^ (14 - h.val) := by have : u.val < cnt.val := hltu; omega
                cases oku with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok
                  constructor
                  · intro hc; cases hc
                  · intro hall
                    have := hoku.mpr (fun u' hu' => hall u' (by omega)); cases this
                | true =>
                  simp only [↓reduceIte]
                  have hprev_u := hoku.mp rfl
                  have hpow64 : 2 ^ (14 - h.val) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h.val ≤ 6)
                  step with rust_heap_slot_spec vh2 h u (by omega) (by omega) (by rw [hvh2]; exact huv) as ⟨pslot, hpslot⟩
                  have hps_v : pslot.val = 2 ^ (14 - h.val) + u.val := by rw [hpslot, hvh2]
                  have hps_lt : pslot.val < 128 := by omega
                  step as ⟨lslot, hlslot⟩
                  step as ⟨rslot, hrslot⟩
                  step as ⟨al, hal⟩
                  step as ⟨ar, har⟩
                  step with rust_pack_pair16_spec al ar as ⟨pair, hpair⟩
                  step as ⟨hl8, hhl8⟩
                  step as ⟨h8, hh8⟩
                  step as ⟨u64, hu64⟩
                  have hhl8_v : hl8.val = 14 := by rw [hhl8, ucast_u8_val _ (by omega)]; exact hvh2
                  have hh8_v : h8.val = h.val := by rw [hh8, ucast_u8_val _ (by omega)]
                  have hu64_v : u64.val = u.val := by rw [hu64, ucast_u64_val _ (by omega)]
                  have hq_lt : (0#u64).val * 2 ^ hl8.val + (2 ^ (hl8.val - h8.val) + u64.val) < 2 ^ 46 := by
                    have h0z : (0#u64).val = 0 := rfl; rw [h0z, hhl8_v, hh8_v, hu64_v]; omega
                  rw [t_ht_node_bridge]
                  step with BlincsShapeProof.rust_shape_t_ht_node_spec 2#u8 0#u64 hl8 h8 u64
                    (by decide) (by omega) (by omega) (by omega) (by rw [hhl8_v, hh8_v, hu64_v]; exact huv) hq_lt as ⟨ctr, _, hctr⟩
                  have hth32 : S.VerifyBackendInst.thash16_in32 sk.p pair ctr ⦃ exp =>
                      bytesToList exp = thash16 (bytesToList sk.p) (bytesToList pair) 32 (u64ToUInt64 ctr) ⦄ :=
                    hS.verify_sound.thash16_in32_spec sk.p pair ctr
                  step with hth32 as ⟨exp, hexp⟩
                  step as ⟨ap, hap⟩
                  step with hS.ct_eq_16_spec ap exp as ⟨beq, hbeq⟩
                  have hexp_spec : bytesToList exp =
                      thash16 (derivePSpec (bytesToList seed) compactShape4)
                        (((bytesToList cache_bytes).drop (2 * (2 ^ (14 - h.val) + u.val) * 16)).take 16 ++
                         ((bytesToList cache_bytes).drop ((2 * (2 ^ (14 - h.val) + u.val) + 1) * 16)).take 16)
                        32 (UInt64.ofNat (tHtNode 2 0 14 h.val u.val)) := by
                    rw [hexp, hsk_p, hpair, hal, har, u64ToUInt64_eq_ofNat, hctr, hhl8_v, hh8_v, hu64_v,
                      hslot_bytes lslot.val (by omega), hslot_bytes rslot.val (by omega),
                      show lslot.val = 2 * (2 ^ (14 - h.val) + u.val) by omega,
                      show rslot.val = 2 * (2 ^ (14 - h.val) + u.val) + 1 by omega]
                  have hap_spec : bytesToList ap = ((bytesToList cache_bytes).drop ((2 ^ (14 - h.val) + u.val) * 16)).take 16 := by
                    rw [hap, hslot_bytes pslot.val (by omega), hps_v]
                  cases beq with
                  | true =>
                    simp only [↓reduceIte]
                    step as ⟨u1, hu1⟩
                    refine ⟨⟨by omega, ?_⟩, by omega⟩
                    have hmatch : bytesToList ap = bytesToList exp := beq_iff_eq.mp hbeq.symm
                    rw [hap_spec, hexp_spec] at hmatch
                    constructor
                    · intro _ u' hu'
                      by_cases hequ : u' = u.val
                      · subst hequ; exact hmatch
                      · exact hprev_u u' (by omega)
                    · intro _; trivial
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    step as ⟨u1, hu1⟩
                    refine ⟨⟨by omega, ?_⟩, by omega⟩
                    have hne : bytesToList ap ≠ bytesToList exp := fun heq => by
                      have := beq_iff_eq.mpr heq; rw [← hbeq] at this; cases this
                    rw [hap_spec, hexp_spec] at hne
                    constructor
                    · intro hc; cases hc
                    · intro hall; exact False.elim (hne (hall u.val (by omega)))
              · simp only [hltu, ↓reduceIte]; apply wp_ok
                have hu_eq : u.val = 2 ^ (14 - h.val) := by have : ¬ (u.val < cnt.val) := hltu; omega
                rw [hu_eq] at hoku; exact hoku
            · exact ⟨by scalar_tac, ⟨fun _ _ hu => by scalar_tac, fun _ => rfl⟩⟩
          step with hinner as ⟨ok2, hok2⟩
          step as ⟨h1, hh1'⟩
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          constructor
          · intro hok2t
            refine ⟨hprev.1, fun h' u' h1' h2' hu' => ?_⟩
            by_cases heqh : h' = h.val
            · subst heqh; exact (hok2.mp hok2t) u' hu'
            · exact hprev.2 h' u' h1' (by omega) hu'
          · intro ⟨_, hall⟩
            exact hok2.mpr (fun u' hu' => hall h.val u' (by omega) (by omega) hu')
      · simp only [hle, ↓reduceIte]; apply wp_ok
        have hh15 : h.val = 15 := by have : ¬ (h.val ≤ vh2.val) := hle; omega
        rw [hh15] at hokc
        exact hokc.trans ⟨fun ⟨hz, ha⟩ => ⟨hz, fun h' u' h1 h2 hu => ha h' u' h1 (by omega) hu⟩,
                          fun ⟨hz, ha⟩ => ⟨hz, fun h' u' h1 h2 hu => ha h' u' h1 (by omega) hu⟩⟩
    · dsimp only
      have hst8 : hstart.val = 8 := by
        have h7 : (7#usize).val = 7 := rfl; have h1 : (1#usize).val = 1 := rfl; omega
      refine ⟨by omega, by omega, hok0_iff.trans ⟨fun hz => ⟨hz, fun _ _ h1 h2 => by omega⟩, fun ⟨hz, _⟩ => hz⟩⟩
  step with hloop1 as ⟨ok2, hok2⟩
  step as ⟨root, hroot⟩
  rw [compute_vk_with_bridge]
  step with BlincsEndToEndProof.rust_compute_vk_with_spec (toFlagBackend S.VerifyBackendInst) hS.verify_sound
    sk.p root blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw as ⟨dvk, hdvk⟩
  have hroot_eq : bytesToList root = ((bytesToList cache_bytes).drop 16).take 16 := by
    rw [hroot]; exact hslot_bytes 1 (by decide)
  have hdvk_eq : bytesToList dvk = vkCommit24 (derivePSpec (bytesToList seed) compactShape4)
      (((bytesToList cache_bytes).drop 16).take 16) compactShape4 := by
    rw [hdvk, hsk_p, hroot_eq, hraw]
  cases ok2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok
    intro ⟨hwf, _⟩; have := hok2.mpr hwf; cases this
  | true =>
    simp only [↓reduceIte]
    have hwf : CompactCacheWellFormed (derivePSpec (bytesToList seed) compactShape4) (bytesToList cache_bytes) := hok2.mp rfl
    have hct : S.VerifyBackendInst.ct_eq_24 dvk vk ⦃ b => b = (bytesToList dvk == bytesToList vk) ⦄ :=
      hS.verify_sound.ct_eq_24_spec dvk vk
    step with hct as ⟨b, hb⟩
    by_cases heq : bytesToList dvk = bytesToList vk
    · have hb1 : b = true := by rw [hb, beq_iff_eq]; exact heq
      simp only [hb1, ↓reduceIte]; apply wp_ok
      exact ⟨hwf, by rw [← hdvk_eq]; exact heq, hsk_seed, hsk_sh, hsk_p, hsk_tree, hsk_prf, heq, hcache1⟩
    · have hb0 : b = false := by rw [hb]; exact beq_false_of_ne heq
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]; apply wp_ok
      intro ⟨_, hvk⟩; rw [← hdvk_eq] at hvk; exact heq hvk

theorem rust_compact_from_seed_and_cache_spec [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (seed : Array Std.U8 32#usize)
    (vk : blincs.blincs_verify.VerifyingKey) (cache_bytes : Array Std.U8 4096#usize) :
    blincs.compact.CompactSigningKey.from_seed_and_cache seed vk cache_bytes ⦃ res =>
      let P := derivePSpec (bytesToList seed) compactShape4
      let expectedVk := vkCommit24 P (((bytesToList cache_bytes).drop 16).take 16) compactShape4
      match res with
      | .Ok csk => CompactCacheWellFormed P (bytesToList cache_bytes) ∧ expectedVk = bytesToList vk ∧ bytesToList csk.vk = bytesToList vk
      | .Err () => ¬ (CompactCacheWellFormed P (bytesToList cache_bytes) ∧ expectedVk = bytesToList vk) ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_seed_and_cache
  exact WP.spec_mono (rust_compact_from_seed_and_cache_with_spec _ (rust_servil_sign_backend_sound hCore) seed vk cache_bytes)
    (fun res hres => by cases res with | Ok csk => exact ⟨hres.1, hres.2.1, hres.2.2.2.2.2.2.2.1⟩ | Err u => cases u; exact hres)

/-- Exact round-trip: `from_seed_with` -> `verifying_key` + `cache_bytes` -> `from_seed_and_cache_with`
    unconditionally accepts and reconstructs a `CompactKeyValid` signing key. -/
theorem rust_compact_cache_roundtrip_spec {T : Type _}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (seed : Array Std.U8 32#usize) :
    (do
      let csk ← blincs.compact.CompactSigningKey.from_seed_with S seed
      let vk ← blincs.compact.CompactSigningKey.verifying_key csk
      let cb ← blincs.compact.CompactSigningKey.cache_bytes csk
      blincs.compact.CompactSigningKey.from_seed_and_cache_with S seed vk cb) ⦃ res =>
      ∃ csk', res = .Ok csk' ∧ CompactKeyValid seed csk' ⦄ := by
  step with rust_compact_from_seed_with_spec S hS seed as ⟨csk, hcsk⟩
  step with rust_compact_verifying_key_spec csk as ⟨vk, hvk⟩
  step with rust_compact_cache_bytes_spec csk as ⟨cb, hcb⟩
  step with rust_compact_from_seed_and_cache_with_spec S hS seed vk cb as ⟨res, hres⟩
  have hcb_slot : ∀ slot (hs : slot < 256),
      ((bytesToList cb).drop (slot * 16)).take 16 =
        bytesToList (csk.cache.val[slot]'(by rw [csk.cache.property]; exact hs)) := by
    intro slot hs
    apply List.ext_getElem
    · simp [bytesToList, cb.property, (csk.cache.val[slot]'(by rw [csk.cache.property]; exact hs)).property]; omega
    · intro k h1 h2
      have hk : k < 16 := by simp [bytesToList, cb.property] at h1; omega
      simp only [bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]
      exact congrArg u8ToUInt8 (by simpa using hcb slot hs k hk)
  have hwf_cb : CompactCacheWellFormed (derivePSpec (bytesToList seed) compactShape4) (bytesToList cb) := by
    refine ⟨?_, ?_⟩
    · simpa only [Nat.zero_mul, List.drop_zero] using (hcb_slot 0 (by decide)).trans hcsk.2.2.2.2.2.2.1
    · intro h u hh1 hh2 hu
      have hpow64 : 2 ^ (14 - h) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 6)
      have hps_lt : 2 ^ (14 - h) + u < 128 := by omega
      have hpow_pred : 2 * 2 ^ (14 - h) = 2 ^ (14 - (h - 1)) := by
        rw [← Nat.pow_succ', show (14 - h).succ = 14 - (h - 1) by omega]
      dsimp only
      rw [hcb_slot (2 ^ (14 - h) + u) (by omega),
          hcb_slot (2 * (2 ^ (14 - h) + u)) (by omega),
          hcb_slot (2 * (2 ^ (14 - h) + u) + 1) (by omega)]
      have hparent := hcsk.2.2.2.2.2.2.2 h u (by omega) hh2 hu
      have hleft := hcsk.2.2.2.2.2.2.2 (h - 1) (2 * u) (by omega) (by omega) (by omega)
      have hright := hcsk.2.2.2.2.2.2.2 (h - 1) (2 * u + 1) (by omega) (by omega) (by omega)
      simp only [show 2 * (2 ^ (14 - h) + u) = 2 ^ (14 - (h - 1)) + 2 * u by omega, Nat.add_assoc] at *
      rw [hparent, hleft, hright]
      have hheq : h = (h - 1) + 1 := by omega
      have hstep : htNodeSpec (deriveSkTreeSpec (bytesToList seed) compactShape4)
          (derivePSpec (bytesToList seed) compactShape4) 2 0 14 ((h - 1) + 1) u =
          thash16 (derivePSpec (bytesToList seed) compactShape4)
            (htNodeSpec (deriveSkTreeSpec (bytesToList seed) compactShape4)
              (derivePSpec (bytesToList seed) compactShape4) 2 0 14 (h - 1) (2 * u) ++
             htNodeSpec (deriveSkTreeSpec (bytesToList seed) compactShape4)
              (derivePSpec (bytesToList seed) compactShape4) 2 0 14 (h - 1) (2 * u + 1))
            32 (UInt64.ofNat (tHtNode 2 0 14 ((h - 1) + 1) u)) := rfl
      rw [← hheq] at hstep
      exact hstep
  have hroot_spec : ((bytesToList cb).drop 16).take 16 =
      htNodeSpec (deriveSkTreeSpec (bytesToList seed) compactShape4)
        (derivePSpec (bytesToList seed) compactShape4) 2 0 14 14 0 := by
    rw [show (16 : Nat) = 1 * 16 by decide, hcb_slot 1 (by decide)]
    exact hcsk.2.2.2.2.2.2.2 14 0 (by decide) (by decide) (by decide)
  have hvk_match : vkCommit24 (derivePSpec (bytesToList seed) compactShape4)
      (((bytesToList cb).drop 16).take 16) compactShape4 = bytesToList vk := by
    rw [hroot_spec, hvk, hcsk.2.2.2.2.2.1]; rfl
  cases res with
  | Err u => cases u; exact False.elim (hres ⟨hwf_cb, hvk_match⟩)
  | Ok csk' =>
    rcases hres with ⟨_, _, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
    refine ⟨csk', rfl, hs1, hs2, hs3, hs4, hs5, ?_, ?_, ?_⟩
    · rw [hs6, hvk, hcsk.2.2.2.2.2.1]
    · have h0 : bytesToList (csk'.cache.val[0]'(by rw [csk'.cache.property]; decide)) =
          bytesToList (csk.cache.val[0]'(by rw [csk.cache.property]; decide)) := by
        apply List.ext_getElem
        · simp [bytesToList, (csk'.cache.val[0]'(by rw [csk'.cache.property]; decide)).property,
                (csk.cache.val[0]'(by rw [csk.cache.property]; decide)).property]
        · intro k h1 h2
          have hk : k < 16 := by simp [bytesToList, (csk'.cache.val[0]'(by rw [csk'.cache.property]; decide)).property] at h1; exact h1
          simp only [bytesToList, List.getElem_map]
          rw [hs7 0 (by decide) k hk, hcb 0 (by decide) k hk]
      rw [h0]; exact hcsk.2.2.2.2.2.2.1
    · intro h u hh1 hh2 hu
      have hslot_lt : 2 ^ (14 - h) + u < 256 := by
        have : 2 ^ (14 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h ≤ 7); omega
      have hsame_nd : bytesToList (csk'.cache.val[2 ^ (14 - h) + u]'(by rw [csk'.cache.property]; exact hslot_lt)) =
          bytesToList (csk.cache.val[2 ^ (14 - h) + u]'(by rw [csk.cache.property]; exact hslot_lt)) := by
        apply List.ext_getElem
        · simp [bytesToList, (csk'.cache.val[2 ^ (14 - h) + u]'(by rw [csk'.cache.property]; exact hslot_lt)).property,
                (csk.cache.val[2 ^ (14 - h) + u]'(by rw [csk.cache.property]; exact hslot_lt)).property]
        · intro k h1 h2
          have hk : k < 16 := by simp [bytesToList, (csk'.cache.val[2 ^ (14 - h) + u]'(by rw [csk'.cache.property]; exact hslot_lt)).property] at h1; exact h1
          simp only [bytesToList, List.getElem_map]
          rw [hs7 (2 ^ (14 - h) + u) hslot_lt k hk, hcb (2 ^ (14 - h) + u) hslot_lt k hk]
      rw [hsame_nd]
      exact hcsk.2.2.2.2.2.2.2 h u hh1 hh2 hu

/-! ### 4. `merkle_push_auth` and `sign_subtree_compact_with` (L0/L1 `SUB_H=10` & L2 `SUB_H=7`) -/

def subLeafFn (skTree P : List UInt8) (layer tree full_hl sub_h sub_idx leaf : Nat) : List UInt8 :=
  wotsPkSpec skTree P layer (tree * 2 ^ full_hl + sub_idx * 2 ^ sub_h + leaf)

def subNodeHash (P : List UInt8) (layer tree full_hl sub_h sub_idx h u : Nat)
    (l r : List UInt8) : List UInt8 :=
  thash16 P (l ++ r) 32 (UInt64.ofNat (tHtNode layer tree full_hl h (sub_idx * 2 ^ (sub_h - h) + u)))

theorem merkleNode_sub_eq_htNodeSpec (skTree P : List UInt8) (layer tree full_hl sub_h sub_idx : Nat) :
    ∀ h (_hh : h ≤ sub_h) u,
      merkleNode (subLeafFn skTree P layer tree full_hl sub_h sub_idx)
        (subNodeHash P layer tree full_hl sub_h sub_idx) h u =
      htNodeSpec skTree P layer tree full_hl h (sub_idx * 2 ^ (sub_h - h) + u) := by
  intro h
  induction h with
  | zero =>
    intro _hh u
    simp only [merkleNode, subLeafFn, htNodeSpec, Nat.sub_zero, Nat.add_assoc]
  | succ m ih =>
    intro hh u
    have hpow : 2 ^ (sub_h - m) = 2 * 2 ^ (sub_h - (m + 1)) := by
      rw [← Nat.pow_succ', show (sub_h - (m + 1)).succ = sub_h - m by omega]
    have h2l : sub_idx * 2 ^ (sub_h - m) + 2 * u = 2 * (sub_idx * 2 ^ (sub_h - (m + 1)) + u) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm sub_idx 2, Nat.mul_assoc, Nat.mul_add]
    have h2r : sub_idx * 2 ^ (sub_h - m) + (2 * u + 1) = 2 * (sub_idx * 2 ^ (sub_h - (m + 1)) + u) + 1 := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm sub_idx 2, Nat.mul_assoc, Nat.mul_add]; omega
    change subNodeHash P layer tree full_hl sub_h sub_idx (m + 1) u
      (merkleNode (subLeafFn skTree P layer tree full_hl sub_h sub_idx)
        (subNodeHash P layer tree full_hl sub_h sub_idx) m (2 * u))
      (merkleNode (subLeafFn skTree P layer tree full_hl sub_h sub_idx)
        (subNodeHash P layer tree full_hl sub_h sub_idx) m (2 * u + 1)) =
      htNodeSpec skTree P layer tree full_hl (m + 1) (sub_idx * 2 ^ (sub_h - (m + 1)) + u)
    rw [ih (by omega) (2 * u), ih (by omega) (2 * u + 1), h2l, h2r]
    rfl

theorem rust_merkle_push_auth_spec {T : Type _} {SUB_H : Std.Usize}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (skTree : List UInt8) (p : Array Std.U8 32#usize)
    (layer : Std.U8) (tree : Std.U64) (full_hl : Std.U8)
    (sub_idx local_target local_idx : Std.Usize)
    (node_in : Array Std.U8 16#usize)
    (slots : Array (Array Std.U8 16#usize) SUB_H) (root : Array Std.U8 16#usize)
    (out : Slice Std.U8) (auth_off : Std.Usize)
    (hlay : layer.val < 4) (hsh1 : 1 ≤ SUB_H.val) (hsh2 : SUB_H.val ≤ full_hl.val)
    (hhl : full_hl.val ≤ 14)
    (hsub : sub_idx.val < 2 ^ (full_hl.val - SUB_H.val))
    (hq_top : tree.val * 2 ^ full_hl.val + 2 ^ full_hl.val < 2 ^ 46)
    (_htgt : local_target.val < 2 ^ SUB_H.val) (hloc : local_idx.val < 2 ^ SUB_H.val)
    (hbound : auth_off.val + SUB_H.val * 16 ≤ out.val.length)
    (hnode : bytesToList node_in = subLeafFn skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val local_idx.val)
    (hslots : MerkleStackInv (subLeafFn skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val)
      (subNodeHash (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) SUB_H local_idx.val slots)
    (hauth_pre : ∀ h (_hh : h < SUB_H.val),
      (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ local_idx.val →
      ((sliceToList out).drop (auth_off.val + h * 16)).take 16 =
        htNodeSpec skTree (bytesToList p) layer.val tree.val full_hl.val h
          (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) :
    blincs.compact.merkle_push_auth S p layer tree full_hl sub_idx local_target local_idx
      node_in slots root out auth_off ⦃ res =>
      ∃ (hlen : res.2.2.val.length = out.val.length),
      MerkleStackInv (subLeafFn skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val)
        (subNodeHash (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) SUB_H (local_idx.val + 1) res.1 ∧
      (local_idx.val + 1 = 2 ^ SUB_H.val →
        bytesToList res.2.1 = htNodeSpec skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) ∧
      (∀ h (_hh : h < SUB_H.val),
        (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ local_idx.val + 1 →
        ((sliceToList res.2.2).drop (auth_off.val + h * 16)).take 16 =
          htNodeSpec skTree (bytesToList p) layer.val tree.val full_hl.val h
            (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < auth_off.val ∨ auth_off.val + SUB_H.val * 16 ≤ idx) →
        res.2.2.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
  let lf := subLeafFn skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val
  let nh := subNodeHash (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val
  unfold blincs.compact.merkle_push_auth blincs.compact.merkle_push_auth_loop
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have hlen_max : out.val.length ≤ Usize.max := out.property
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hh : s.2.2.2.2.2.1.val ≤ SUB_H.val) (hlen : s.2.2.1.val.length = out.val.length),
      (∀ idx (hidx : idx < out.val.length),
        (idx < auth_off.val ∨ auth_off.val + SUB_H.val * 16 ≤ idx) →
        s.2.2.1.val[idx]'(by omega) = out.val[idx]'hidx) ∧
      if s.2.2.2.2.2.2 then
        MerkleStackInv lf nh SUB_H (local_idx.val + 1) s.1 ∧
        local_idx.val + 1 < 2 ^ SUB_H.val ∧
        (∀ k (hk : k < SUB_H.val),
          (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val + 1 →
          ((sliceToList s.2.2.1).drop (auth_off.val + k * 16)).take 16 =
            merkleNode lf nh k ((local_target.val / 2 ^ k) ^^^ 1))
      else
        s.2.2.2.2.1.val = local_idx.val / 2 ^ s.2.2.2.2.2.1.val ∧
        local_idx.val % 2 ^ s.2.2.2.2.2.1.val = 2 ^ s.2.2.2.2.2.1.val - 1 ∧
        bytesToList s.2.2.2.1 = merkleNode lf nh s.2.2.2.2.2.1.val s.2.2.2.2.1.val ∧
        (s.2.2.2.2.2.1.val = SUB_H.val → bytesToList s.2.1 = merkleNode lf nh SUB_H.val 0) ∧
        (∀ k (hk1 : s.2.2.2.2.2.1.val ≤ k) (hk2 : k < SUB_H.val), (local_idx.val / 2 ^ k) % 2 = 1 →
          bytesToList (s.1.val[k]'(by have := s.1.property; scalar_tac)) = merkleNode lf nh k (local_idx.val / 2 ^ k - 1)) ∧
        (∀ k (hk : k < SUB_H.val),
          (if k < s.2.2.2.2.2.1.val then (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val + 1
           else (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val) →
          ((sliceToList s.2.2.1).drop (auth_off.val + k * 16)).take 16 =
            merkleNode lf nh k ((local_target.val / 2 ^ k) ^^^ 1)))
    (measure := fun s => (SUB_H.val - s.2.2.2.2.2.1.val) + (if s.2.2.2.2.2.2 then 0 else 1))
  · intro ⟨sl, rt, buf, nd, u, h, dn⟩ ⟨hh, hlen, hfr, hstate⟩
    dsimp only at hh hlen hfr hstate
    unfold blincs.compact.merkle_push_auth_loop.body
    by_cases hlt : h < SUB_H
    · simp only [hlt, ↓reduceIte]; have hhv : h.val < SUB_H.val := hlt
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hsl, hlt_max, hauth⟩
        apply wp_ok
        refine ⟨hlen, hsl, fun heq => by omega, ?_, hfr⟩
        intro k hk hle
        rw [hauth k hk hle, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ k (by omega)]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hu, hlow, hnd, _, hsl_hi, hauth⟩
        have hu_lt : u.val < 2 ^ (SUB_H.val - h.val) := by
          have hpow : 2 ^ h.val * 2 ^ (SUB_H.val - h.val) = 2 ^ SUB_H.val := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hu]; exact Nat.div_lt_of_lt_mul (by omega)
        step as ⟨sh, hsh⟩
        have hsh_val : sh.val = local_target.val / 2 ^ h.val := by
          have : sh.val = local_target.val >>> h.val := hsh
          rw [Nat.shiftRight_eq_div_pow] at this; exact this
        step as ⟨sib_u, _, hsib_bv⟩
        have hsib_val : sib_u.val = (local_target.val / 2 ^ h.val) ^^^ 1 := by
          have h1 := congrArg BitVec.toNat hsib_bv
          rw [BitVec.toNat_xor] at h1
          change sib_u.val = sh.val ^^^ 1 at h1
          rw [h1, hsh_val]
        have hout1_spec :
            (if u = sib_u then do
              let i2 ← h * blincs.blincs_verify.shape.N
              let i3 ← auth_off + i2
              blincs.params.write_node16 buf i3 nd
             else ok buf) ⦃ buf1 =>
              ∃ (hlen1 : buf1.val.length = out.val.length),
              (∀ idx (hidx : idx < out.val.length),
                (idx < auth_off.val ∨ auth_off.val + SUB_H.val * 16 ≤ idx) →
                buf1.val[idx]'(by omega) = out.val[idx]'hidx) ∧
              (∀ k (hk : k < SUB_H.val),
                (if k ≤ h.val then (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val + 1
                 else (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val) →
                ((sliceToList buf1).drop (auth_off.val + k * 16)).take 16 =
                  merkleNode lf nh k ((local_target.val / 2 ^ k) ^^^ 1)) ⦄ := by
          by_cases hmatch : u = sib_u
          · simp only [hmatch, ↓reduceIte, hN]
            step as ⟨i2, hi2⟩; step as ⟨aoff, haoff⟩
            have haoff_eq : aoff.val = auth_off.val + h.val * 16 := by omega
            step with rust_write_node16_spec buf aoff nd (by omega) as ⟨buf1, hlen1, hwr1, hfr1⟩
            refine ⟨by omega, ?_, ?_⟩
            · intro idx hidx hout
              rw [hfr1 idx (by omega) (by omega)]; exact hfr idx hidx hout
            · intro k hk hcond
              by_cases hkh : k = h.val
              · subst hkh
                have ht := slice_take16_eq_bytesToList (s := buf1) (off := aoff.val) (node := nd) (by omega) hwr1
                rw [haoff_eq] at ht; rw [ht, hnd]
                have hueq : u.val = (local_target.val / 2 ^ h.val) ^^^ 1 := by
                  rw [congrArg UScalar.val hmatch, hsib_val]
                rw [hueq]
              · have hsame : ((sliceToList buf1).drop (auth_off.val + k * 16)).take 16 =
                    ((sliceToList buf).drop (auth_off.val + k * 16)).take 16 := by
                  apply List.ext_getElem
                  · simp [sliceToList, hlen1, hlen]
                  · intro j hj1 hj2
                    have hj : j < 16 := by simp [sliceToList, hlen1] at hj1; omega
                    simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                    rw [hfr1 (auth_off.val + k * 16 + j) (by omega) (by by_cases hlt' : k < h.val <;> omega)]
                rw [hsame]; apply hauth k hk
                by_cases hlt' : k < h.val
                · simp only [hlt', ↓reduceIte]; simp only [show k ≤ h.val by omega, ↓reduceIte] at hcond; exact hcond
                · simp only [hlt', ↓reduceIte]; simp only [show ¬ (k ≤ h.val) by omega, ↓reduceIte] at hcond; exact hcond
          · simp only [hmatch, ↓reduceIte]; apply wp_ok
            refine ⟨hlen, hfr, ?_⟩
            intro k hk hcond
            apply hauth k hk
            by_cases hkh : k = h.val
            · subst hkh
              simp only [show ¬ (h.val < h.val) by omega, ↓reduceIte]
              simp only [le_refl, ↓reduceIte] at hcond
              have hne : (local_target.val / 2 ^ h.val) ^^^ 1 ≠ local_idx.val / 2 ^ h.val := by
                intro heq; apply hmatch; apply UScalar.eq_of_val_eq; omega
              exact ((merkle_visited_step local_idx.val h.val ((local_target.val / 2 ^ h.val) ^^^ 1) hlow).mp hcond).resolve_right hne
            · by_cases hlt' : k < h.val
              · simp only [hlt', ↓reduceIte]; simp only [show k ≤ h.val by omega, ↓reduceIte] at hcond; exact hcond
              · simp only [hlt', ↓reduceIte]; simp only [show ¬ (k ≤ h.val) by omega, ↓reduceIte] at hcond; exact hcond
        step with hout1_spec as ⟨buf1, hlen1, hfr1, hauth1⟩
        step as ⟨par, _, hpar_bv⟩
        have hpar_val : par.val = u.val % 2 := by
          have h1 := congrArg BitVec.toNat hpar_bv
          rw [BitVec.toNat_and] at h1
          change par.val = u.val &&& 1 at h1
          rw [h1, Nat.and_one_is_mod]
        by_cases heven : par = 0#usize
        · simp only [heven, ↓reduceIte]
          have hu_even : (local_idx.val / 2 ^ h.val) % 2 = 0 := by
            have : par.val = 0 := congrArg UScalar.val heven; omega
          step as ⟨sl1, hsl1⟩
          refine ⟨⟨by omega, hlen1, hfr1, ?_⟩, by simp only [↓reduceIte]; omega⟩
          simp only [↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · intro k hk hodd
            by_cases hkh : k = h.val
            · subst hkh
              rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_self, hnd]
              have hsucc := (merkle_carry_succ_div local_idx.val h.val hlow).1
              rw [hsucc, show local_idx.val / 2 ^ h.val + 1 - 1 = u.val by omega]
            · rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : h.val ≠ k)]
              by_cases hlt' : k < h.val
              · exfalso
                have hmod0 := (merkle_carry_succ_div local_idx.val h.val hlow).2
                have hpow : 2 ^ h.val = 2 ^ k * 2 ^ (h.val - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
                have h2 : 2 ^ (h.val - k) = 2 * 2 ^ (h.val - k - 1) := by
                  rw [← Nat.pow_succ', show (h.val - k - 1).succ = h.val - k by omega]
                have hdvd : (2 ^ k * 2) ∣ (local_idx.val + 1) := by
                  have hdv : 2 ^ h.val ∣ (local_idx.val + 1) := Nat.dvd_of_mod_eq_zero hmod0
                  rw [hpow, h2, ← Nat.mul_assoc] at hdv
                  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hdv
                rcases hdvd with ⟨q, hq⟩
                have hposk : 0 < 2 ^ k := Nat.pow_pos (by decide)
                have hdiv2 : (local_idx.val + 1) / 2 ^ k = 2 * q := by
                  rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ hposk]
                omega
              · have hsame := merkle_no_carry_hi local_idx.val h.val k hlow hu_even (by omega)
                rw [hsame] at hodd ⊢
                exact hsl_hi k (by omega) hk hodd
          · by_contra hge
            have heqmax : local_idx.val = 2 ^ SUB_H.val - 1 := by omega
            have hpow : 2 ^ SUB_H.val = 2 ^ h.val * (2 * 2 ^ (SUB_H.val - h.val - 1)) := by
              have h2 : 2 ^ (SUB_H.val - h.val) = 2 * 2 ^ (SUB_H.val - h.val - 1) := by
                rw [← Nat.pow_succ', show (SUB_H.val - h.val - 1).succ = SUB_H.val - h.val by omega]
              rw [← h2, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            have hqpos : 0 < 2 ^ (SUB_H.val - h.val - 1) := Nat.pow_pos (by decide)
            have hphpos : 0 < 2 ^ h.val := Nat.pow_pos (by decide)
            have hdiv : (2 ^ SUB_H.val - 1) / 2 ^ h.val = 2 * 2 ^ (SUB_H.val - h.val - 1) - 1 := by
              have hle1 : 2 ^ h.val * (2 * 2 ^ (SUB_H.val - h.val - 1) - 1) ≤ 2 ^ SUB_H.val - 1 := by
                rw [hpow, Nat.mul_sub_left_distrib, Nat.mul_one]; omega
              have hlt2 : 2 ^ SUB_H.val - 1 < 2 ^ h.val * (2 * 2 ^ (SUB_H.val - h.val - 1)) := by omega
              have h1 := Nat.div_le_div_right (c := 2 ^ h.val) hle1
              rw [Nat.mul_div_cancel_left _ hphpos] at h1
              have h2 := Nat.div_lt_of_lt_mul hlt2
              omega
            rw [heqmax, hdiv] at hu_even; omega
          · intro k hk hle
            apply hauth1 k hk
            by_cases hlek : k ≤ h.val
            · simp only [hlek, ↓reduceIte]; exact hle
            · simp only [hlek, ↓reduceIte]
              exact merkle_not_visited_gt local_idx.val h.val k ((local_target.val / 2 ^ k) ^^^ 1) hlow hu_even (by omega) hle
        · simp only [heven, ↓reduceIte]
          have hu_odd : (local_idx.val / 2 ^ h.val) % 2 = 1 := by
            have : par.val ≠ 0 := fun h0 => heven (UScalar.eq_of_val_eq h0); omega
          step as ⟨left_nd, hleft_nd⟩
          have hleft_spec : bytesToList left_nd = merkleNode lf nh h.val (u.val - 1) := by
            rw [hleft_nd, hu]; exact hsl_hi h.val (le_refl _) hhv hu_odd
          step with rust_pack_pair16_spec left_nd nd as ⟨pair, hpair⟩
          step as ⟨pu, hpu⟩
          have hpu_val : pu.val = u.val / 2 := by
            have : pu.val = u.val >>> 1 := hpu
            rw [Nat.shiftRight_eq_div_pow] at this; simpa using this
          step as ⟨ph, hph⟩
          step as ⟨dsh, hdsh⟩
          step as ⟨sh_sub, hsh_sub, _⟩
          have hsub_shift : sh_sub.val = sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) := by
            have hsh : sh_sub.val = (sub_idx.val <<< dsh.val) % Usize.size := hsh_sub
            rw [Nat.shiftLeft_eq] at hsh
            have hlt_pow : sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) < 2 ^ (full_hl.val - (h.val + 1)) := by
              have hmul : sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) <
                  2 ^ (full_hl.val - SUB_H.val) * 2 ^ (SUB_H.val - (h.val + 1)) :=
                Nat.mul_lt_mul_of_pos_right hsub (Nat.pow_pos (by decide))
              rw [← Nat.pow_add, show full_hl.val - SUB_H.val + (SUB_H.val - (h.val + 1)) = full_hl.val - (h.val + 1) by omega] at hmul
              exact hmul
            have hle14 : 2 ^ (full_hl.val - (h.val + 1)) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have hlt_u : sub_idx.val * 2 ^ dsh.val < Usize.size := by rw [show dsh.val = SUB_H.val - (h.val + 1) by omega]; scalar_tac
            rw [hsh, Nat.mod_eq_of_lt hlt_u, show dsh.val = SUB_H.val - (h.val + 1) by omega]
          have hpu_lt_sub : pu.val < 2 ^ (SUB_H.val - (h.val + 1)) := by
            rw [hpu_val]
            have : 2 ^ (SUB_H.val - h.val) = 2 * 2 ^ (SUB_H.val - (h.val + 1)) := by
              rw [← Nat.pow_succ', show (SUB_H.val - (h.val + 1)).succ = SUB_H.val - h.val by omega]
            omega
          have hgu_lt_full : sh_sub.val + pu.val < 2 ^ (full_hl.val - (h.val + 1)) := by
            rw [hsub_shift]
            have h1 : (sub_idx.val + 1) * 2 ^ (SUB_H.val - (h.val + 1)) ≤
                2 ^ (full_hl.val - SUB_H.val) * 2 ^ (SUB_H.val - (h.val + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [← Nat.pow_add, show full_hl.val - SUB_H.val + (SUB_H.val - (h.val + 1)) = full_hl.val - (h.val + 1) by omega,
                Nat.add_mul, Nat.one_mul] at h1
            omega
          have hgu_le_u : sh_sub.val + pu.val ≤ Usize.max := by
            have : 2 ^ (full_hl.val - (h.val + 1)) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          step as ⟨gu_u, hgu_u⟩
          step as ⟨gu64, hgu64⟩
          step as ⟨ph8, hph8⟩
          have hgu64_v : gu64.val = sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) + pu.val := by
            have h1 : gu64.val = gu_u.val := by
              rw [hgu64, ucast_u64_val _ (by
                have h2 : 2 ^ (full_hl.val - (h.val + 1)) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : full_hl.val - (h.val + 1) ≤ 14)
                omega)]
            omega
          have hph8_v : ph8.val = h.val + 1 := by rw [hph8, ucast_u8_val _ (by omega)]; omega
          have hq_b : tree.val * 2 ^ full_hl.val + (2 ^ (full_hl.val - ph8.val) + gu64.val) < 2 ^ 46 := by
            have hpow2 : 2 ^ (full_hl.val - ph8.val) + 2 ^ (full_hl.val - ph8.val) ≤ 2 ^ full_hl.val := by
              have : 2 ^ (full_hl.val - ph8.val) + 2 ^ (full_hl.val - ph8.val) = 2 ^ (full_hl.val - ph8.val + 1) := by
                rw [Nat.pow_succ]; omega
              rw [this]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            rw [hph8_v] at hpow2 ⊢; omega
          rw [t_ht_node_bridge]
          step with BlincsShapeProof.rust_shape_t_ht_node_spec layer tree full_hl ph8 gu64
            hlay (by omega) (by omega) (by omega) (by rw [hgu64_v, hph8_v]; omega) hq_b as ⟨ctr, _, hctr⟩
          have hth32 : S.VerifyBackendInst.thash16_in32 p pair ctr ⦃ nd1 =>
              bytesToList nd1 = thash16 (bytesToList p) (bytesToList pair) 32 (u64ToUInt64 ctr) ⦄ :=
            hS.verify_sound.thash16_in32_spec p pair ctr
          step with hth32 as ⟨nd1, hnd1⟩
          have hnd1_spec : bytesToList nd1 = merkleNode lf nh (h.val + 1) pu.val := by
            have hctr_u : u64ToUInt64 ctr = UInt64.ofNat (tHtNode layer.val tree.val full_hl.val (h.val + 1)
                (sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) + pu.val)) := by
              rw [u64ToUInt64_eq_ofNat, hctr, hph8_v, hgu64_v]
            rw [hnd1, hpair, hleft_spec, hnd, hctr_u]
            change thash16 (bytesToList p) (merkleNode lf nh h.val (u.val - 1) ++ merkleNode lf nh h.val u.val) 32
              (UInt64.ofNat (tHtNode layer.val tree.val full_hl.val (h.val + 1)
                (sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) + pu.val))) =
              merkleNode lf nh (h.val + 1) pu.val
            rw [show u.val - 1 = 2 * pu.val by omega, show u.val = 2 * pu.val + 1 by omega]; rfl
          have hlow1 : local_idx.val % 2 ^ (h.val + 1) = 2 ^ (h.val + 1) - 1 :=
            merkle_carry_step_mod local_idx.val h.val hlow hu_odd
          have hpu_div : pu.val = local_idx.val / 2 ^ (h.val + 1) := by
            rw [hpu_val, hu, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          by_cases htop : ph = SUB_H
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh_top : h.val + 1 = SUB_H.val := by have : ph.val = SUB_H.val := congrArg UScalar.val htop; omega
            have hpu0 : pu.val = 0 := by rw [hpu_div, hh_top]; exact Nat.div_eq_of_lt hloc
            refine ⟨⟨le_refl _, hlen1, hfr1, ?_⟩, by simp; omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [← hh_top]; exact hpu_div, by rw [← hh_top]; exact hlow1,
              by rw [← hh_top]; exact hnd1_spec,
              fun _ => by rw [hnd1_spec, hh_top, hpu0], fun k hk1 hk2 => by omega, ?_⟩
            intro k hk hcond
            apply hauth1 k hk
            simp only [show k ≤ h.val by omega, ↓reduceIte]
            simp only [show k < SUB_H.val by omega, ↓reduceIte] at hcond; exact hcond
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh_lt : ph.val < SUB_H.val := by
              have : ph.val ≠ SUB_H.val := fun hc => htop (UScalar.eq_of_val_eq hc); omega
            refine ⟨⟨by omega, hlen1, hfr1, ?_⟩, by simp; omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [hph]; exact hpu_div, by rw [hph]; exact hlow1, by rw [hph]; exact hnd1_spec,
              fun hc => by omega, fun k hk1 hk2 => hsl_hi k (by omega) hk2, ?_⟩
            intro k hk hcond
            apply hauth1 k hk
            by_cases hlek : k ≤ h.val
            · simp only [hlek, ↓reduceIte]; simp only [show k < ph.val by omega, ↓reduceIte] at hcond; exact hcond
            · simp only [hlek, ↓reduceIte]; simp only [show ¬ (k < ph.val) by omega, ↓reduceIte] at hcond; exact hcond
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hh_eq : h.val = SUB_H.val := by scalar_tac
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate
        rcases hstate with ⟨hsl, hlt_max, hauth⟩
        refine ⟨hlen, hsl, fun heq => by omega, ?_, hfr⟩
        intro k hk hle; rw [hauth k hk hle, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ k (by omega)]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate
        rcases hstate with ⟨hu, hlow, hnd, hrt, _, hauth⟩
        have hmax_loc : local_idx.val = 2 ^ SUB_H.val - 1 := by
          rw [hh_eq, Nat.mod_eq_of_lt hloc] at hlow; exact hlow
        refine ⟨hlen, ?_, ?_, ?_, hfr⟩
        · intro k hk hodd; exfalso; rw [hmax_loc] at hodd
          have h2 : 2 ^ (SUB_H.val - k) = 2 * 2 ^ (SUB_H.val - k - 1) := by
            rw [← Nat.pow_succ', show (SUB_H.val - k - 1).succ = SUB_H.val - k by omega]
          have hd : 2 ^ SUB_H.val / 2 ^ k = 2 * 2 ^ (SUB_H.val - k - 1) := by
            have : 2 ^ SUB_H.val = 2 ^ k * (2 * 2 ^ (SUB_H.val - k - 1)) := by
              rw [← h2, ← Nat.pow_add, Nat.add_sub_of_le (by omega : k ≤ SUB_H.val)]
            rw [this, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
          have hpos_sub : 0 < 2 ^ SUB_H.val := Nat.pow_pos (by decide)
          rw [Nat.sub_add_cancel hpos_sub, hd] at hodd; omega
        · intro _
          rw [hrt hh_eq, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ SUB_H.val (le_refl _)]
          simp
        · intro k hk hle
          have h1 := hauth k hk (by simp only [show k < h.val by omega, ↓reduceIte]; exact hle)
          rw [h1, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ k (by omega)]
  · refine ⟨by scalar_tac, rfl, fun _ _ _ => rfl, ?_⟩
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0z : (0#usize).val = 0 := rfl
    refine ⟨by rw [h0z]; simp, by rw [h0z]; exact Nat.mod_one _, by rw [h0z]; exact hnode, fun hc => by rw [h0z] at hc; omega,
      fun k _ hk => hslots k hk, fun k hk hcond => ?_⟩
    rw [h0z] at hcond
    simp only [Nat.not_lt_zero, ↓reduceIte] at hcond
    rw [hauth_pre k hk hcond, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ k (by omega)]

theorem rust_sign_subtree_compact_with_spec {T : Type _} (SUB_H : Std.Usize)
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (csk : blincs.compact.CompactSigningKey)
    (layer : Std.U8) (tree : Std.U64) (full_hl : Std.U8)
    (sub_idx local_target : Std.Usize) (digest : Array Std.U8 16#usize)
    (out : Slice Std.U8) (layer_off : Std.Usize)
    (hlay : layer.val < 4) (hsh1 : 1 ≤ SUB_H.val) (hsh2 : SUB_H.val ≤ full_hl.val)
    (hhl : full_hl.val ≤ 14)
    (hsub : sub_idx.val < 2 ^ (full_hl.val - SUB_H.val))
    (hq_top : tree.val * 2 ^ full_hl.val + 2 ^ full_hl.val < 2 ^ 46)
    (htgt : local_target.val < 2 ^ SUB_H.val)
    (hbound : layer_off.val + 1024 + SUB_H.val * 16 ≤ out.val.length) :
    blincs.compact.CompactSigningKey.sign_subtree_compact_with SUB_H S csk
      layer tree full_hl sub_idx local_target digest out layer_off ⦃ res =>
      ∃ (hlen : res.2.val.length = out.val.length),
      bytesToList res.1 = htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
        layer.val tree.val full_hl.val SUB_H.val sub_idx.val ∧
      (∀ c (_hc : c < 64),
        ((sliceToList res.2).drop (layer_off.val + c * 16)).take 16 =
          wotsSignElemSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
            layer.val (tree.val * 2 ^ full_hl.val + sub_idx.val * 2 ^ SUB_H.val + local_target.val)
            (bytesToList digest) c) ∧
      (∀ h (_hh : h < SUB_H.val),
        ((sliceToList res.2).drop (layer_off.val + 1024 + h * 16)).take 16 =
          htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
            layer.val tree.val full_hl.val h
            (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < layer_off.val ∨ layer_off.val + 1024 + SUB_H.val * 16 ≤ idx) →
        res.2.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
  unfold blincs.compact.CompactSigningKey.sign_subtree_compact_with blincs.params.SecretKey.public_seed
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have hlen_max : out.val.length ≤ Usize.max := out.property
  have hU64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  step with wots_layer_len_spec as ⟨wlen, hwlen⟩
  step as ⟨auth_off, hauth_off⟩
  step as ⟨sh_t, hsh_t, _⟩
  have hsh_t_v : sh_t.val = tree.val * 2 ^ full_hl.val := by
    have h1 : sh_t.val = (tree.val <<< full_hl.val) % U64.size := hsh_t
    rw [Nat.shiftLeft_eq] at h1
    have hlt64 : tree.val * 2 ^ full_hl.val < U64.size := by
      rw [hU64]; exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ (2 ^ full_hl.val)) hq_top) (by decide : 2 ^ 46 < 2 ^ 64)
    rw [h1, Nat.mod_eq_of_lt hlt64]
  step as ⟨sub64, hsub64⟩
  have hsub_lt14 : sub_idx.val < 2 ^ 14 := by
    have : 2 ^ (full_hl.val - SUB_H.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : full_hl.val - SUB_H.val ≤ 14)
    omega
  have hsub64_v : sub64.val = sub_idx.val := by rw [hsub64]; scalar_tac
  step as ⟨sh_s, hsh_s, _⟩
  have hsh_s_v : sh_s.val = sub_idx.val * 2 ^ SUB_H.val := by
    have h1 : sh_s.val = (sub64.val <<< SUB_H.val) % U64.size := hsh_s
    rw [Nat.shiftLeft_eq, hsub64_v] at h1
    have hmul : sub_idx.val * 2 ^ SUB_H.val < 2 ^ full_hl.val := by
      have hm := Nat.mul_lt_mul_of_pos_right hsub (Nat.pow_pos (by decide : 0 < 2) (n := SUB_H.val))
      rw [← Nat.pow_add, Nat.sub_add_cancel hsh2] at hm; exact hm
    have hlt64 : sub_idx.val * 2 ^ SUB_H.val < U64.size := by rw [hU64]; omega
    rw [h1, Nat.mod_eq_of_lt hlt64]
  have hpos_sum_lt : sh_t.val + sh_s.val + 2 ^ SUB_H.val ≤ tree.val * 2 ^ full_hl.val + 2 ^ full_hl.val := by
    have h1 : (sub_idx.val + 1) * 2 ^ SUB_H.val ≤ 2 ^ (full_hl.val - SUB_H.val) * 2 ^ SUB_H.val :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← Nat.pow_add, Nat.sub_add_cancel hsh2, Nat.add_mul, Nat.one_mul] at h1
    rw [hsh_t_v, hsh_s_v]; omega
  step as ⟨pos_base, hpos_base⟩
  step as ⟨n_leaves, hn_leaves, _⟩
  have hnl_v : n_leaves.val = 2 ^ SUB_H.val := by
    have h1 : n_leaves.val = (1 <<< SUB_H.val) % Usize.size := hn_leaves
    rw [Nat.shiftLeft_eq, Nat.one_mul] at h1
    have hle14 : 2 ^ SUB_H.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hlt_u : 2 ^ SUB_H.val < Usize.size := by scalar_tac
    rw [h1, Nat.mod_eq_of_lt hlt_u]
  unfold blincs.compact.CompactSigningKey.sign_subtree_compact_with_loop
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hl : s.2.2.2.val ≤ 2 ^ SUB_H.val) (hlen : s.1.val.length = out.val.length),
      MerkleStackInv (subLeafFn (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val)
        (subNodeHash (bytesToList csk.sk.p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) SUB_H s.2.2.2.val s.2.1 ∧
      (s.2.2.2.val = 2 ^ SUB_H.val →
        bytesToList s.2.2.1 = htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) ∧
      (local_target.val < s.2.2.2.val → ∀ c (hc : c < 64),
        ((sliceToList s.1).drop (layer_off.val + c * 16)).take 16 =
          wotsSignElemSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
            layer.val (pos_base.val + local_target.val) (bytesToList digest) c) ∧
      (∀ h (hh : h < SUB_H.val),
        (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ s.2.2.2.val →
        ((sliceToList s.1).drop (auth_off.val + h * 16)).take 16 =
          htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p) layer.val tree.val full_hl.val h
            (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < layer_off.val ∨ layer_off.val + 1024 + SUB_H.val * 16 ≤ idx) →
        s.1.val[idx]'(by omega) = out.val[idx]'hidx))
    (measure := fun s => 2 ^ SUB_H.val - s.2.2.2.val)
  · intro ⟨buf, sl, rt, loc⟩ ⟨hl, hlen, hsl, hrt, hwots, hauth, hfr⟩
    dsimp only at hl hlen hsl hrt hwots hauth hfr
    unfold blincs.compact.CompactSigningKey.sign_subtree_compact_with_loop.body
    by_cases hlt : loc < n_leaves
    · simp only [hlt, ↓reduceIte]; have hlv : loc.val < 2 ^ SUB_H.val := by have : loc.val < n_leaves.val := hlt; omega
      have hbr :
          (if loc = local_target then do
            let i ← lift (UScalar.cast .U64 loc)
            let i1 ← pos_base + i
            let (wpk1, out2) ← blincs.one_time.wots_sign_capture_with S csk.sk layer i1 digest buf layer_off
            ok (out2, wpk1)
           else do
            let i ← lift (UScalar.cast .U64 loc)
            let i1 ← pos_base + i
            let wpk1 ← blincs.one_time.wots_pk_single_with S csk.sk layer i1
            ok (buf, wpk1)) ⦃ p =>
            ∃ (hlen1 : p.1.val.length = out.val.length),
            bytesToList p.2 = subLeafFn (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
              layer.val tree.val full_hl.val SUB_H.val sub_idx.val loc.val ∧
            (local_target.val < loc.val + 1 → ∀ c (hc : c < 64),
              ((sliceToList p.1).drop (layer_off.val + c * 16)).take 16 =
                wotsSignElemSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
                  layer.val (pos_base.val + local_target.val) (bytesToList digest) c) ∧
            (∀ h (hh : h < SUB_H.val),
              (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ loc.val →
              ((sliceToList p.1).drop (auth_off.val + h * 16)).take 16 =
                htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p) layer.val tree.val full_hl.val h
                  (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
            (∀ idx (hidx : idx < out.val.length),
              (idx < layer_off.val ∨ layer_off.val + 1024 + SUB_H.val * 16 ≤ idx) →
              p.1.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
        by_cases hmt : loc = local_target
        · simp only [hmt, ↓reduceIte]
          step as ⟨l64, hl64⟩
          have hl64_v : l64.val = loc.val := by rw [hl64]; scalar_tac
          step as ⟨pos, hpos⟩
          step with rust_wots_sign_capture_with_spec S hS csk.sk layer pos digest buf layer_off
            hlay (by omega) (by omega) as ⟨wpk, buf1, hlen1, hwpk, hcap, hfr1⟩
          refine ⟨by omega, ?_, ?_, ?_, ?_⟩
          · unfold subLeafFn; rw [hwpk, hpos, hpos_base, hsh_t_v, hsh_s_v, hl64_v, congrArg UScalar.val hmt]
          · intro _ c hc
            rw [hcap c hc, show pos.val = pos_base.val + local_target.val by rw [hpos, hl64_v, congrArg UScalar.val hmt]]
          · intro h hh hle
            have hsame : ((sliceToList buf1).drop (auth_off.val + h * 16)).take 16 =
                ((sliceToList buf).drop (auth_off.val + h * 16)).take 16 := by
              apply List.ext_getElem
              · simp [sliceToList, hlen1, hlen]
              · intro k hk1 hk2
                have hk : k < 16 := by simp [sliceToList, hlen1] at hk1; omega
                simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                rw [hfr1 (auth_off.val + h * 16 + k) (by omega) (Or.inr (by omega))]
            rw [hsame]; exact hauth h hh (by rw [congrArg UScalar.val hmt]; exact hle)
          · intro idx hidx hout
            rw [hfr1 idx (by omega) (by omega)]; exact hfr idx hidx hout
        · simp only [hmt, ↓reduceIte]
          step as ⟨l64, hl64⟩
          have hl64_v : l64.val = loc.val := by rw [hl64]; scalar_tac
          step as ⟨pos, hpos⟩
          step with rust_wots_pk_single_with_spec S hS csk.sk layer pos hlay (by omega) as ⟨wpk, hwpk⟩
          refine ⟨hlen, ?_, ?_, hauth, hfr⟩
          · unfold subLeafFn; rw [hwpk, hpos, hpos_base, hsh_t_v, hsh_s_v, hl64_v]
          · intro hlt'
            have hne : loc.val ≠ local_target.val := fun heq => hmt (UScalar.eq_of_val_eq heq)
            exact hwots (by omega)
      step with hbr as ⟨buf1, wpk, hlen1, hwpk, hwots1, hauth1, hfr1⟩
      step with rust_merkle_push_auth_spec S hS (bytesToList csk.sk.sk_tree) csk.sk.p
        layer tree full_hl sub_idx local_target loc wpk sl rt buf1 auth_off
        hlay hsh1 hsh2 hhl hsub hq_top htgt hlv (by omega) hwpk hsl hauth1
        as ⟨sl1, rt1, buf2, hlen2, hsl1, hrt1, hauth2, hfr2⟩
      step as ⟨loc1, hloc1⟩
      refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [hloc1]; exact hsl1
      · intro hfull; exact hrt1 (by omega)
      · intro htlt c hc
        have hsame : ((sliceToList buf2).drop (layer_off.val + c * 16)).take 16 =
            ((sliceToList buf1).drop (layer_off.val + c * 16)).take 16 := by
          apply List.ext_getElem
          · simp [sliceToList, hlen2, hlen1]
          · intro k hk1 hk2
            have hk : k < 16 := by simp [sliceToList, hlen2] at hk1; omega
            simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
            rw [hfr2 (layer_off.val + c * 16 + k) (by omega) (Or.inl (by omega))]
        rw [hsame]; exact hwots1 (by omega) c hc
      · intro h hh hle; exact hauth2 h hh (by omega)
      · intro idx hidx hout
        rw [hfr2 idx (by omega) (by omega)]; exact hfr1 idx hidx hout
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have heq_nl : loc.val = 2 ^ SUB_H.val := by have : ¬ (loc.val < n_leaves.val) := hlt; omega
      refine ⟨hlen, hrt heq_nl, ?_, ?_, hfr⟩
      · intro c hc
        rw [show tree.val * 2 ^ full_hl.val + sub_idx.val * 2 ^ SUB_H.val + local_target.val =
          pos_base.val + local_target.val by omega]
        exact hwots (by omega) c hc
      · intro h hh
        rw [show layer_off.val + 1024 + h * 16 = auth_off.val + h * 16 by omega]
        apply hauth h hh
        have hpow : 2 ^ h * 2 ^ (SUB_H.val - h) = 2 ^ SUB_H.val := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hdiv : local_target.val / 2 ^ h < 2 ^ (SUB_H.val - h) := Nat.div_lt_of_lt_mul (by omega)
        have hxor := nat_xor_one_lt_pow (by omega : 1 ≤ SUB_H.val - h) hdiv
        have hmul : (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ 2 ^ (SUB_H.val - h) * 2 ^ h :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_comm (2 ^ (SUB_H.val - h))] at hmul; omega
  · refine ⟨by scalar_tac, rfl, fun _ _ hodd => by simp at hodd, fun hc => by
        have hpos : 0 < 2 ^ SUB_H.val := Nat.pow_pos (by decide); scalar_tac,
      fun hc => by scalar_tac, fun h _ hle => by
        have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
        have : 1 * 2 ^ h ≤ (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
        scalar_tac, fun _ _ _ => rfl⟩

/-! ### 5. Unified All-Shape Pre-Release Gate (`finalize_and_verify_sig_with`) -/

/-- Exact all-shape crash-only pre-release gate theorem (`blincs::finalize_and_verify_sig_with`),
    shared by BOTH host `SigningKey` (all wire-valid Option 3 + Design X shapes `8 <= H <= 46`)
    and `#![no_std]` `CompactSigningKey` (`[10, 10, 14]`):
    1. **Completeness:** if `second` is `none` or `some other` with `other = sig`, AND
       `parseHeaderSpec sig = some hdrSpec`, AND `H_VK(hdr.p, reconstructRootSpec hdr x sig, hdr.shape) = vk`,
       then `finalize_and_verify_sig_with` returns `ok ()`.
    2. **Fail-closed soundness:** on ANY double-execution mismatch, malformed header, or `H_VK`
       mismatch, `finalize_and_verify_sig_with` returns `fail Error.panic` (crash-only fail-stop). -/
theorem rust_finalize_and_verify_sig_with_spec {T : Type _}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (vk : Array Std.U8 24#usize) (x : Array Std.U8 32#usize)
    (sig : Slice Std.U8) (second : Option (Slice Std.U8)) :
    let doubleOk : Prop := ∀ other, second = some other → sliceToList sig = sliceToList other
    let okCond : Prop := ∃ hdrSpec,
      parseHeaderSpec (sliceToList sig) = some hdrSpec ∧
      vkCommit24 hdrSpec.p (reconstructRootSpec hdrSpec (bytesToList x) (sliceToList sig))
        hdrSpec.shape.raw = bytesToList vk
    ((doubleOk ∧ okCond) → blincs.finalize_and_verify_sig_with S vk x sig second = ok ()) ∧
    (¬ (doubleOk ∧ okCond) → blincs.finalize_and_verify_sig_with S vk x sig second = fail Error.assertionFailure) := by
  intro doubleOk okCond
  have hparse_wp :
      blincs.blincs_verify.verified_path.parse_and_validate_header sig ⦃ o =>
        match o with
        | some hdr =>
          BlincsShapeProof.ParsedHeaderValid (toFlagHdr hdr) ∧
          sig.val.length = (BlincsShapeProof.shapeToSpec (toFlagShape hdr.shape)).sigLen ∧
          parseHeaderSpec (sliceToList sig) = some (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
        | none =>
          parseHeaderSpec (sliceToList sig) = none ⦄ := by
    rw [parse_and_validate_header_bridge]
    step with BlincsShapeProof.rust_parse_and_validate_header_spec sig as ⟨o, ho⟩
    cases o with
    | none => exact ho
    | some hdr => exact ho
  rcases wp_exists_ok hparse_wp with ⟨oHdr, hoHdr_eq, hoHdr_spec⟩
  have hbody :
      (do
        let o ← blincs.blincs_verify.verified_path.parse_and_validate_header sig
        let ok1 ← match o with
          | none => ok false
          | some hdr => do
            let root ← blincs.blincs_verify.verified_path.reconstruct_root_from_x_with S.VerifyBackendInst hdr x sig
            let a ← blincs.blincs_verify.shape.Shape.to_bytes hdr.shape
            let candidate_vk ← blincs.blincs_verify.verified_path.compute_vk_with S.VerifyBackendInst hdr.p root a
            S.VerifyBackendInst.ct_eq_24 candidate_vk vk
        massert ok1) =
      if okCond then ok () else fail Error.assertionFailure := by
    rw [hoHdr_eq]; simp only [bind_ok]
    cases oHdr with
    | none =>
      have hnok : ¬ okCond := by
        rintro ⟨hs, hp, _⟩; rw [hoHdr_spec] at hp; cases hp
      simp only [bind_ok, hnok, ↓reduceIte, massert, Bool.false_eq_true]
    | some hdr =>
      rcases hoHdr_spec with ⟨hval, hslen, hparse_eq⟩
      have hrec_wp :
          blincs.blincs_verify.verified_path.reconstruct_root_from_x_with S.VerifyBackendInst hdr x sig ⦃ root =>
            bytesToList root = reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
              (bytesToList x) (sliceToList sig) ⦄ := by
        rw [reconstruct_root_from_x_with_bridge]
        exact BlincsEndToEndProof.rust_reconstruct_root_from_x_with_spec
          (toFlagBackend S.VerifyBackendInst) hS.verify_sound (toFlagHdr hdr) x sig hval hslen
      rcases wp_exists_ok hrec_wp with ⟨root, hrec_eq, hroot⟩
      have hcvk_wp :
          blincs.blincs_verify.verified_path.compute_vk_with S.VerifyBackendInst hdr.p root hdr.shape.raw ⦃ cvk =>
            bytesToList cvk = vkCommit24 (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).p
              (reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
                (bytesToList x) (sliceToList sig))
              (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).shape.raw ⦄ := by
        rw [compute_vk_with_bridge]
        exact WP.spec_mono (BlincsEndToEndProof.rust_compute_vk_with_spec
            (toFlagBackend S.VerifyBackendInst) hS.verify_sound hdr.p root hdr.shape.raw) (fun cvk hcvk => by
          rw [hcvk, hroot]; rfl)
      rcases wp_exists_ok hcvk_wp with ⟨cvk, hcvk_eq, hcvk⟩
      rcases wp_exists_ok (hS.verify_sound.ct_eq_24_spec cvk vk) with ⟨eq24, hct24_eq, heq24⟩
      have hct24_eq' : S.VerifyBackendInst.ct_eq_24 cvk vk = ok eq24 := hct24_eq
      have htobytes : blincs.blincs_verify.shape.Shape.to_bytes hdr.shape = ok hdr.shape.raw := rfl
      simp only [hrec_eq, bind_ok, htobytes, hcvk_eq, hct24_eq']
      have hok_iff : okCond ↔
          vkCommit24 (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).p
            (reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
              (bytesToList x) (sliceToList sig))
            (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).shape.raw = bytesToList vk := by
        constructor
        · rintro ⟨hs, hp, hvk⟩; rw [hparse_eq] at hp; cases hp; exact hvk
        · intro hvk; exact ⟨_, hparse_eq, hvk⟩
      by_cases hvk : vkCommit24 (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).p
          (reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
            (bytesToList x) (sliceToList sig))
          (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).shape.raw = bytesToList vk
      · have hok : okCond := hok_iff.mpr hvk
        have heq1 : eq24 = true := by rw [heq24, hcvk, beq_iff_eq]; exact hvk
        simp only [heq1, hok, ↓reduceIte, massert]
      · have hnok : ¬ okCond := fun h => hvk (hok_iff.mp h)
        have heq0 : eq24 = false := by rw [heq24, hcvk]; exact beq_false_of_ne hvk
        simp only [heq0, hnok, ↓reduceIte, massert, Bool.false_eq_true]
  cases second with
  | none =>
    have hrun : blincs.finalize_and_verify_sig_with S vk x sig none =
        if okCond then ok () else fail Error.assertionFailure := by
      unfold blincs.finalize_and_verify_sig_with
      simp only [bind_ok]
      exact hbody
    constructor
    · intro ⟨_, hok⟩; rw [hrun]; simp only [hok, ↓reduceIte]
    · intro hnot
      have hnok : ¬ okCond := fun h => hnot ⟨(fun _ h' => by cases h'), h⟩
      rw [hrun]; simp only [hnok, ↓reduceIte]
  | some other =>
    rcases wp_exists_ok (rust_ct_eq_bytes_spec sig other) with ⟨eqb, hct_eq, heqb⟩
    have hrun_eq : sliceToList sig = sliceToList other →
        blincs.finalize_and_verify_sig_with S vk x sig (some other) =
          if okCond then ok () else fail Error.assertionFailure := by
      intro heq
      have heqb1 : eqb = true := by rw [heqb]; simp [heq]
      unfold blincs.finalize_and_verify_sig_with
      simp only [hct_eq, bind_ok, heqb1, massert, ↓reduceIte]
      exact hbody
    have hrun_ne : sliceToList sig ≠ sliceToList other →
        blincs.finalize_and_verify_sig_with S vk x sig (some other) = fail Error.assertionFailure := by
      intro hne
      have heqb0 : eqb = false := by rw [heqb]; simp [hne]
      unfold blincs.finalize_and_verify_sig_with
      simp only [hct_eq, bind_ok, heqb0, massert, Bool.false_eq_true, ↓reduceIte, bind_fail]
    constructor
    · intro ⟨hdbl, hok⟩
      rw [hrun_eq (hdbl other rfl)]; simp only [hok, ↓reduceIte]
    · intro hnot
      by_cases hdbl : sliceToList sig = sliceToList other
      · have hnok : ¬ okCond := fun h => hnot ⟨fun o ho => by cases ho; exact hdbl, h⟩
        rw [hrun_eq hdbl]; simp only [hnok, ↓reduceIte]
      · exact hrun_ne hdbl

/-! ### 6. `assemble_once_with` (C1 Checks), `sign_into_with`, & End-to-End Signer-to-Verifier Round-Trip -/

private theorem array_preserve_drop_take {n : Std.Usize} (a1 a2 : Array Std.U8 n)
    (lo hi a len : Nat) (hdisj : a + len ≤ lo ∨ hi ≤ a)
    (hfr : ∀ idx (hidx : idx < n.val), (idx < lo ∨ hi ≤ idx) →
      a2.val[idx]'(by rw [a2.property]; exact hidx) = a1.val[idx]'(by rw [a1.property]; exact hidx)) :
    ((bytesToList a2).drop a).take len = ((bytesToList a1).drop a).take len := by
  apply List.ext_getElem
  · simp [bytesToList, a1.property, a2.property]
  · intro k hk1 hk2
    have hkl : k < len ∧ a + k < n.val := by
      simp [bytesToList, a2.property] at hk1; omega
    simp only [bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]
    exact congrArg u8ToUInt8 (hfr (a + k) hkl.2 (by omega))

set_option maxHeartbeats 800000 in
/-- Core signature-assembly theorem: given a valid `CompactSigningKey` and `(r, x)`,
    `assemble_once_with` passes BOTH C1 checks (`ct_eq_16 sub_root cached_sub` and
    `ct_eq_24 computed_vk self.vk`) WITHOUT panicking and produces the exact canonical
    5,972-byte signature layout matching `(seed, r, x)`. -/
theorem rust_compact_assemble_once_with_spec {T : Type _}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (seed : Array Std.U8 32#usize) (csk : blincs.compact.CompactSigningKey)
    (hcsk : CompactKeyValid seed csk)
    (r x : Array Std.U8 32#usize) (out : Array Std.U8 5972#usize) :
    let P := derivePSpec (bytesToList seed) compactShape4
    let skTree := deriveSkTreeSpec (bytesToList seed) compactShape4
    let sel := parseSelectorSpec (bytesToList x) compactShapeSpec 0
    let xs := sel.1
    let j := sel.2
    let leaf0 := j % 1024
    let tree0 := j / 1024
    let leaf1 := tree0 % 1024
    let tree1 := tree0 / 1024
    let leaf2 := tree1
    let forsRoot := forsRootSpec skTree P j
    let l0Root := htNodeSpec skTree P 0 tree0 10 10 0
    let l1Root := htNodeSpec skTree P 1 tree1 10 10 0
    blincs.compact.CompactSigningKey.assemble_once_with S csk r x out ⦃ sig =>
      (bytesToList sig).length = 5972 ∧
      (bytesToList sig).take 4 = compactShape4 ∧
      ((bytesToList sig).drop 4).take 32 = P ∧
      ((bytesToList sig).drop 36).take 32 = bytesToList r ∧
      (∀ i, i < 11 → ((bytesToList sig).drop (68 + i * 16)).take 16 = forsSecretSpec skTree j i (xs.getD i 0)) ∧
      (∀ i h, i < 11 → h < 12 →
        ((bytesToList sig).drop (68 + ((h + 1) * 11 + i) * 16)).take 16 =
          forsTreeNodeSpec skTree P j i h ((xs.getD i 0 / 2 ^ h) ^^^ 1)) ∧
      (∀ c, c < 64 → ((bytesToList sig).drop (2356 + c * 16)).take 16 = wotsSignElemSpec skTree P 0 (tree0 * 1024 + leaf0) forsRoot c) ∧
      (∀ h, h < 10 → ((bytesToList sig).drop (3380 + h * 16)).take 16 = htNodeSpec skTree P 0 tree0 10 h ((leaf0 / 2 ^ h) ^^^ 1)) ∧
      (∀ c, c < 64 → ((bytesToList sig).drop (3540 + c * 16)).take 16 = wotsSignElemSpec skTree P 1 (tree1 * 1024 + leaf1) l0Root c) ∧
      (∀ h, h < 10 → ((bytesToList sig).drop (4564 + h * 16)).take 16 = htNodeSpec skTree P 1 tree1 10 h ((leaf1 / 2 ^ h) ^^^ 1)) ∧
      (∀ c, c < 64 → ((bytesToList sig).drop (4724 + c * 16)).take 16 = wotsSignElemSpec skTree P 2 leaf2 l1Root c) ∧
      (∀ h, h < 14 → ((bytesToList sig).drop (5748 + h * 16)).take 16 = htNodeSpec skTree P 2 0 14 h ((leaf2 / 2 ^ h) ^^^ 1)) ⦄ := by
  rcases hcsk with ⟨hseed, hshape, hP, hskTree, hskPrf, hvk, _hcache0, hcache⟩
  unfold blincs.compact.CompactSigningKey.assemble_once_with
    blincs.params.SecretKey.public_seed
    blincs.blincs_verify.shape.Shape.to_bytes
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have hU64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hK32 : blincs.blincs_verify.shape.KEY_LEN = 32#usize := by unfold blincs.blincs_verify.shape.KEY_LEN; rfl
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  have hBH : blincs.blincs_verify.shape.BASE_HEADER_LEN = 68#usize := by unfold blincs.blincs_verify.shape.BASE_HEADER_LEN; rfl
  have hmin : blincs.params.COMPACT_CACHE_MIN_H = 7#usize := by unfold blincs.params.COMPACT_CACHE_MIN_H; rfl
  have hs4_bytes : bytesToList blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw = compactShape4 := by
    unfold blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14 compactShape4 bytesToList; decide
  simp only [bind_ok]
  step as ⟨s0, hs0⟩; step as ⟨out1, hout1⟩
  step as ⟨s1, hs1⟩; step as ⟨out2, hout2⟩
  step as ⟨s2, hs2⟩; step as ⟨out3, hout3⟩
  step as ⟨s3, hs3⟩; step as ⟨out_hdr, hout_hdr⟩
  -- Header copy loop `assemble_once_with_loop0` (`P` at `4..36`, `r` at `36..68`):
  have hloop0 :
      blincs.compact.CompactSigningKey.assemble_once_with_loop0 r out_hdr csk.sk.p 0#usize ⦃ o4 =>
        (bytesToList o4).take 4 = compactShape4 ∧
        ((bytesToList o4).drop 4).take 32 = bytesToList csk.sk.p ∧
        ((bytesToList o4).drop 36).take 32 = bytesToList r ⦄ := by
    unfold blincs.compact.CompactSigningKey.assemble_once_with_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hi : s.2.val ≤ 32),
        (∀ k (hk : k < 4),
          s.1.val[k]'(by have hp : s.1.val.length = 5972 := s.1.property; omega) =
            blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw.val[k]'(by
              have hp : blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw.val.length = 4 :=
                blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw.property
              omega)) ∧
        (∀ k (hk : k < s.2.val),
          s.1.val[4 + k]'(by have hp : s.1.val.length = 5972 := s.1.property; omega) =
            csk.sk.p.val[k]'(by have hp : csk.sk.p.val.length = 32 := csk.sk.p.property; omega)) ∧
        (∀ k (hk : k < s.2.val),
          s.1.val[36 + k]'(by have hp : s.1.val.length = 5972 := s.1.property; omega) =
            r.val[k]'(by have hp : r.val.length = 32 := r.property; omega)))
      (measure := fun s => 32 - s.2.val)
    · intro ⟨cur, i⟩ ⟨hi, hh4, hpk, hrk⟩
      dsimp only at hi hh4 hpk hrk
      unfold blincs.compact.CompactSigningKey.assemble_once_with_loop0.body
      rw [hK32]
      by_cases hlt : i < 32#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := hlt
        step as ⟨b1, hb1⟩; step as ⟨i2, hi2⟩; step as ⟨o1, ho1⟩
        step as ⟨b2, hb2⟩; step as ⟨i4, hi4⟩; step as ⟨o2, ho2⟩
        step as ⟨i5, hi5⟩
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro k hk
          rw [ho2, ho1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i4.val ≠ k),
            List.getElem_set_ne (by omega : i2.val ≠ k)]; exact hh4 k hk
        · intro k hk
          rw [ho2, ho1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i4.val ≠ 4 + k)]
          by_cases hki : k = i.val
          · subst hki; simp only [show i2.val = 4 + i.val by omega, List.getElem_set_self, hb1]
          · simp only [List.getElem_set_ne (by omega : i2.val ≠ 4 + k)]; exact hpk k (by omega)
        · intro k hk
          rw [ho2]; simp only [Array.set_val_eq]
          by_cases hki : k = i.val
          · subst hki; simp only [show i4.val = 36 + i.val by omega, List.getElem_set_self, hb2]
          · simp only [List.getElem_set_ne (by omega : i4.val ≠ 36 + k), ho1, Array.set_val_eq,
              List.getElem_set_ne (by omega : i2.val ≠ 36 + k)]; exact hrk k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi32 : i.val = 32 := by scalar_tac
        refine ⟨?_, ?_, ?_⟩
        · rw [← hs4_bytes]; apply List.ext_getElem
          · simp [bytesToList, cur.property, blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw.property]
          · intro k h1 h2
            have hk : k < 4 := by simp [bytesToList, cur.property] at h1; omega
            simp only [bytesToList, List.getElem_take, List.getElem_map]; exact congrArg u8ToUInt8 (hh4 k hk)
        · apply List.ext_getElem
          · simp [bytesToList, cur.property, csk.sk.p.property]
          · intro k h1 h2
            have hk : k < 32 := by simp [bytesToList, cur.property] at h1; omega
            simp only [bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]; exact congrArg u8ToUInt8 (hpk k (by omega))
        · apply List.ext_getElem
          · simp [bytesToList, cur.property, r.property]
          · intro k h1 h2
            have hk : k < 32 := by simp [bytesToList, cur.property] at h1; omega
            simp only [bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]; exact congrArg u8ToUInt8 (hrk k (by omega))
    · refine ⟨by scalar_tac, ?_, fun _ hk => by scalar_tac, fun _ hk => by scalar_tac⟩
      intro k hk
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [hout_hdr, hout3, hout2, hout1, hs0, hs1, hs2, hs3, Array.set_val_eq]
  step with hloop0 as ⟨out4, ho4_sh, ho4_p, ho4_r⟩
  -- Parse selector `(fors_idx, j)`:
  rw [parse_selector_bridge]
  step with BlincsCodingProof.rust_parse_selector_spec x (toFlagShape blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14) 0#u32
    volatile_shape_valid (by rw [volatile_shape_spec]; decide) as ⟨fors_idx, j, hfi_map, hj_eq, hj_lt46, hfi_lt⟩
  rw [volatile_shape_spec] at hfi_map hj_eq
  have hj_lt34 : j.val < 2 ^ 34 := by
    rw [hj_eq]; unfold parseSelectorSpec; dsimp only
    rw [compactShapeSpec_loBits, Nat.zero_mul, Nat.zero_add]
    exact Nat.mod_lt _ (by decide)
  have hfi_getD : ∀ i (hi : i < 11),
      (fors_idx.val[i]'(by rw [fors_idx.property]; exact hi)).val =
        (parseSelectorSpec (bytesToList x) compactShapeSpec 0).1.getD i 0 := by
    intro i hi
    have h1 := congrArg (fun l => l[i]?) hfi_map
    have hlen1 : i < (fors_idx.val.map (fun w => w.val)).length := by simp [fors_idx.property]; exact hi
    rw [List.getElem?_eq_getElem hlen1, List.getElem_map] at h1
    simp only [List.getD, ← h1, Option.getD_some]
  -- FORS sign (`68 .. 2356`):
  step as ⟨sl0, back0, hsl0, hback0⟩
  rw [hBH]
  have hbound_fors : (68#usize).val + 2288 ≤ sl0.val.length := by rw [hsl0, out4.property]; decide
  step with rust_fors_sign_compact_with_spec S hS csk.sk j fors_idx sl0 68#usize
    hj_lt46 hfi_lt hbound_fors as ⟨fors_root, sl1, hsl1_len, hfors_root, hfors_sec, hfors_auth, hfors_fr⟩
  step with fors_section_len_spec as ⟨fslen, hfslen⟩
  step as ⟨off, hoff⟩
  have hoff_v : off.val = 2356 := by omega
  -- Split `j` into `(leaf0, tree0, leaf1, tree1, leaf2)`:
  step with vol_h0_spec as ⟨vh0, hvh0⟩
  step as ⟨sh0, hsh0, _⟩; step as ⟨m0, hm0⟩; step as ⟨j_l0, _, hj_l0_bv⟩; step as ⟨leaf0, hleaf0⟩
  step as ⟨tree0, htree0⟩
  step with vol_h1_spec as ⟨vh1, hvh1⟩
  step as ⟨sh1, hsh1, _⟩; step as ⟨m1, hm1⟩; step as ⟨t_l1, _, ht_l1_bv⟩; step as ⟨leaf1, hleaf1⟩
  step as ⟨tree1, htree1⟩; step as ⟨leaf2, hleaf2⟩; step as ⟨vh0_u8, hvh0_u8⟩
  have hm0_v : m0.val = 1023 := by
    have h1 : sh0.val = (1 <<< vh0.val) % U64.size := hsh0
    rw [Nat.shiftLeft_eq, Nat.one_mul, hvh0, hU64, Nat.mod_eq_of_lt (by decide)] at h1; omega
  have hleaf0_v : leaf0.val = j.val % 1024 := by
    have h1 := congrArg BitVec.toNat hj_l0_bv
    rw [BitVec.toNat_and] at h1
    change j_l0.val = j.val &&& m0.val at h1
    rw [hm0_v, show (1023 : Nat) = 2 ^ 10 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at h1
    have hlt1024 : j_l0.val < 1024 := by rw [h1]; exact Nat.mod_lt _ (by decide)
    rw [hleaf0, ucast_usize_val _ (by omega)]; exact h1
  have htree0_v : tree0.val = j.val / 1024 := by
    have h1 : tree0.val = j.val >>> vh0.val := htree0
    rw [Nat.shiftRight_eq_div_pow, hvh0] at h1; exact h1
  have hm1_v : m1.val = 1023 := by
    have h1 : sh1.val = (1 <<< vh1.val) % U64.size := hsh1
    rw [Nat.shiftLeft_eq, Nat.one_mul, hvh1, hU64, Nat.mod_eq_of_lt (by decide)] at h1; omega
  have hleaf1_v : leaf1.val = tree0.val % 1024 := by
    have h1 := congrArg BitVec.toNat ht_l1_bv
    rw [BitVec.toNat_and] at h1
    change t_l1.val = tree0.val &&& m1.val at h1
    rw [hm1_v, show (1023 : Nat) = 2 ^ 10 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at h1
    have hlt1024 : t_l1.val < 1024 := by rw [h1]; exact Nat.mod_lt _ (by decide)
    rw [hleaf1, ucast_usize_val _ (by omega)]; exact h1
  have htree1_v : tree1.val = tree0.val / 1024 := by
    have h1 : tree1.val = tree0.val >>> vh1.val := htree1
    rw [Nat.shiftRight_eq_div_pow, hvh1] at h1; exact h1
  have hleaf2_v : leaf2.val = tree1.val := by
    have : tree1.val < 16384 := by omega
    rw [hleaf2, ucast_usize_val _ (by omega)]
  have hvh0_u8_v : vh0_u8.val = 10 := by rw [hvh0_u8, ucast_u8_val _ (by omega), hvh0]
  let out5 := back0 sl1
  have hout5_val : out5.val = sl1.val := by
    simp only [out5, hback0]; exact Array.from_slice_val out4 sl1 (by rw [hsl1_len, hsl0, out4.property])
  have ho5_fr : ∀ idx (hidx : idx < 5972), (idx < 68 ∨ 2356 ≤ idx) →
      out5.val[idx]'(by rw [out5.property]; exact hidx) = out4.val[idx]'(by rw [out4.property]; exact hidx) := by
    intro idx hidx hcond
    have h1 := hfors_fr idx (by rw [hsl0, out4.property]; exact hidx) (by omega)
    simpa only [hout5_val, hsl0] using h1
  -- Layer 0 (`2356 .. 3540`):
  step as ⟨sl2, back1, hsl2, hback1⟩
  have h210 : (2 : Nat) ^ 10 = 1024 := by decide
  have hq0 : tree0.val * 2 ^ vh0_u8.val + 2 ^ vh0_u8.val < 2 ^ 46 := by
    rw [hvh0_u8_v, h210]; omega
  have h0u_val : (0#usize).val = 0 := rfl
  have h10u_val : (10#usize).val = 10 := rfl
  have h0_lay : (0#u8).val < 4 := by decide
  have h0_sh1 : 1 ≤ (10#usize).val := by rw [h10u_val]; decide
  have h0_sh2 : (10#usize).val ≤ vh0_u8.val := by rw [h10u_val, hvh0_u8_v]
  have h0_hl : vh0_u8.val ≤ 14 := by rw [hvh0_u8_v]; decide
  have h0_sub : (0#usize).val < 2 ^ (vh0_u8.val - (10#usize).val) := by rw [h0u_val, h10u_val, hvh0_u8_v]; decide
  have h0_tgt : leaf0.val < 2 ^ (10#usize).val := by rw [h10u_val, h210, hleaf0_v]; exact Nat.mod_lt _ (by decide)
  have h0_bnd : off.val + 1024 + (10#usize).val * 16 ≤ sl2.val.length := by
    have hp : out5.val.length = 5972 := out5.property; rw [hsl2, hp, hoff_v, h10u_val]; decide
  step with rust_sign_subtree_compact_with_spec 10#usize S hS csk 0#u8 tree0 vh0_u8 0#usize leaf0 fors_root sl2 off
    h0_lay h0_sh1 h0_sh2 h0_hl h0_sub hq0 h0_tgt h0_bnd as ⟨l0_root, sl3, hsl3_len, hl0_root, hl0_wots, hl0_auth, hl0_fr⟩
  rw [hN]; step as ⟨i14, hi14⟩; step with wots_layer_len_spec as ⟨wlen1, hwlen1⟩
  step as ⟨i16, hi16⟩; step as ⟨off1, hoff1⟩
  have hi14_v : i14.val = 160 := by have h16u : (16#usize).val = 16 := rfl; omega
  have hoff1_v : off1.val = 3540 := by omega
  step as ⟨vh1_u8, hvh1_u8⟩
  have hvh1_u8_v : vh1_u8.val = 10 := by rw [hvh1_u8, ucast_u8_val _ (by omega), hvh1]
  let out6 := back1 sl3
  have hout6_val : out6.val = sl3.val := by
    simp only [out6, hback1]; exact Array.from_slice_val out5 sl3 (by rw [hsl3_len, hsl2, out5.property])
  have ho6_fr : ∀ idx (hidx : idx < 5972), (idx < 2356 ∨ 3540 ≤ idx) →
      out6.val[idx]'(by rw [out6.property]; exact hidx) = out5.val[idx]'(by rw [out5.property]; exact hidx) := by
    intro idx hidx hcond
    have h1 := hl0_fr idx (by rw [hsl2, out5.property]; exact hidx) (by omega)
    simpa only [hout6_val, hsl2] using h1
  -- Layer 1 (`3540 .. 4724`):
  step as ⟨sl5, back2, hsl5, hback2⟩
  have hq1 : tree1.val * 2 ^ vh1_u8.val + 2 ^ vh1_u8.val < 2 ^ 46 := by
    rw [hvh1_u8_v, h210]; omega
  have h1_lay : (1#u8).val < 4 := by decide
  have h1_sh2 : (10#usize).val ≤ vh1_u8.val := by rw [h10u_val, hvh1_u8_v]
  have h1_hl : vh1_u8.val ≤ 14 := by rw [hvh1_u8_v]; decide
  have h1_sub : (0#usize).val < 2 ^ (vh1_u8.val - (10#usize).val) := by rw [h0u_val, h10u_val, hvh1_u8_v]; decide
  have h1_tgt : leaf1.val < 2 ^ (10#usize).val := by rw [h10u_val, h210, hleaf1_v]; exact Nat.mod_lt _ (by decide)
  have h1_bnd : off1.val + 1024 + (10#usize).val * 16 ≤ sl5.val.length := by
    have hp : out6.val.length = 5972 := out6.property; rw [hsl5, hp, hoff1_v, h10u_val]; decide
  step with rust_sign_subtree_compact_with_spec 10#usize S hS csk 1#u8 tree1 vh1_u8 0#usize leaf1 l0_root sl5 off1
    h1_lay h0_sh1 h1_sh2 h1_hl h1_sub hq1 h1_tgt h1_bnd as ⟨l1_root, sl6, hsl6_len, hl1_root, hl1_wots, hl1_auth, hl1_fr⟩
  step as ⟨i18, hi18⟩; step as ⟨i19, hi19⟩; step as ⟨off2, hoff2⟩
  have hi18_v : i18.val = 160 := by have h16u : (16#usize).val = 16 := rfl; omega
  have hoff2_v : off2.val = 4724 := by omega
  let out7 := back2 sl6
  have hout7_val : out7.val = sl6.val := by
    simp only [out7, hback2]; exact Array.from_slice_val out6 sl6 (by rw [hsl6_len, hsl5, out6.property])
  have ho7_fr : ∀ idx (hidx : idx < 5972), (idx < 3540 ∨ 4724 ≤ idx) →
      out7.val[idx]'(by rw [out7.property]; exact hidx) = out6.val[idx]'(by rw [out6.property]; exact hidx) := by
    intro idx hidx hcond
    have h1 := hl1_fr idx (by rw [hsl5, out6.property]; exact hidx) (by omega)
    simpa only [hout7_val, hsl5] using h1
  -- Layer 2 lower subtree (`SUB_H = 7`, `4724 .. 5860`):
  rw [hmin]
  step as ⟨sub_idx, hsub_idx⟩
  have hsub_v : sub_idx.val = leaf2.val / 128 := by
    have h1 : sub_idx.val = leaf2.val >>> 7 := hsub_idx
    rw [Nat.shiftRight_eq_div_pow] at h1; exact h1
  step with compact_cache_sub_leaves_spec as ⟨sub_leaves, hsub_leaves⟩
  step as ⟨sub_mask, hsub_mask⟩
  step as ⟨loc_tgt, _, hloc_tgt_bv⟩
  have hloct_v : loc_tgt.val = leaf2.val % 128 := by
    have h1 := congrArg BitVec.toNat hloc_tgt_bv
    rw [BitVec.toNat_and] at h1
    change loc_tgt.val = leaf2.val &&& sub_mask.val at h1
    rw [show sub_mask.val = 2 ^ 7 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod] at h1; exact h1
  step with vol_h2_spec as ⟨vh2, hvh2⟩
  step as ⟨vh2_u8, hvh2_u8⟩
  have hvh2_u8_v : vh2_u8.val = 14 := by rw [hvh2_u8, ucast_u8_val _ (by omega), hvh2]
  step as ⟨sl7, back3, hsl7, hback3⟩
  have h7u_val : (7#usize).val = 7 := rfl
  have h2_lay : (2#u8).val < 4 := by decide
  have h2_sh1 : 1 ≤ (7#usize).val := by rw [h7u_val]; decide
  have h2_sh2 : (7#usize).val ≤ vh2_u8.val := by rw [h7u_val, hvh2_u8_v]; decide
  have h2_hl : vh2_u8.val ≤ 14 := by rw [hvh2_u8_v]
  have h2_sub : sub_idx.val < 2 ^ (vh2_u8.val - (7#usize).val) := by rw [hvh2_u8_v, h7u_val]; omega
  have h2_q : (0#u64).val * 2 ^ vh2_u8.val + 2 ^ vh2_u8.val < 2 ^ 46 := by
    have h0u64 : (0#u64).val = 0 := rfl; rw [h0u64, hvh2_u8_v]; decide
  have h2_tgt : loc_tgt.val < 2 ^ (7#usize).val := by rw [h7u_val, hloct_v]; exact Nat.mod_lt _ (by decide)
  have h2_bnd : off2.val + 1024 + (7#usize).val * 16 ≤ sl7.val.length := by
    have hp : out7.val.length = 5972 := out7.property; rw [hsl7, hp, hoff2_v, h7u_val]; decide
  step with rust_sign_subtree_compact_with_spec 7#usize S hS csk 2#u8 0#u64 vh2_u8 sub_idx loc_tgt l1_root sl7 off2
    h2_lay h2_sh1 h2_sh2 h2_hl h2_sub h2_q h2_tgt h2_bnd as ⟨sub_root, sl8, hsl8_len, hsub_root, hl2_wots, hl2_auth_lo, hl2_fr⟩
  let out8 := back3 sl8
  have hout8_val : out8.val = sl8.val := by
    simp only [out8, hback3]; exact Array.from_slice_val out7 sl8 (by rw [hsl8_len, hsl7, out7.property])
  have ho8_fr : ∀ idx (hidx : idx < 5972), (idx < 4724 ∨ 5860 ≤ idx) →
      out8.val[idx]'(by rw [out8.property]; exact hidx) = out7.val[idx]'(by rw [out7.property]; exact hidx) := by
    intro idx hidx hcond
    have h1 := hl2_fr idx (by rw [hsl7, out7.property]; exact hidx) (by omega)
    simpa only [hout8_val, hsl7] using h1
  -- C1 check #1: `ct_eq_16 sub_root self.cache[heap_slot(14, 7, sub_idx)]`
  have hcs1 : (7#usize).val ≤ vh2.val := by rw [h7u_val, hvh2]; decide
  have hcs2 : vh2.val - (7#usize).val ≤ 14 := by rw [h7u_val, hvh2]; decide
  have hcs3 : sub_idx.val < 2 ^ (vh2.val - (7#usize).val) := by rw [h7u_val, hvh2]; omega
  step with rust_heap_slot_spec vh2 7#usize sub_idx hcs1 hcs2 hcs3 as ⟨cslot, hcslot⟩
  have hcslot_eq : cslot.val = 2 ^ (14 - 7) + sub_idx.val := by rw [hcslot, hvh2]
  have hcslot_lt : cslot.val < 256 := by omega
  step as ⟨cached_sub, hcached_sub⟩
  have hsub_match : bytesToList sub_root = bytesToList cached_sub := by
    rw [hsub_root, hskTree, hP, hvh2_u8_v]
    have hca := hcache 7 sub_idx.val (by decide) (by decide) (by omega)
    rw [hcached_sub]
    simp only [hcslot_eq] at hca ⊢
    exact hca.symm
  step with hS.ct_eq_16_spec sub_root cached_sub as ⟨b_c1, hb_c1⟩
  have hb_c1_true : b_c1 = true := by rw [hb_c1]; simp [hsub_match]
  simp only [hb_c1_true, massert, ↓reduceIte, bind_ok]
  step as ⟨auth2_off, hauth2_off⟩
  have ha2_v : auth2_off.val = 5748 := by omega
  -- Upper L2 auth copy loop `assemble_once_with_loop1` (`h = 7..13`, `5860 .. 5972`):
  have hloop1 :
      blincs.compact.CompactSigningKey.assemble_once_with_loop1 vh2 csk.cache out8 auth2_off sub_idx 7#usize ⦃ o9 =>
        (∀ h (hh1 : 7 ≤ h) (hh2 : h < 14),
          ((bytesToList o9).drop (5748 + h * 16)).take 16 =
            htNodeSpec (deriveSkTreeSpec (bytesToList seed) compactShape4)
              (derivePSpec (bytesToList seed) compactShape4) 2 0 14 h ((leaf2.val / 2 ^ h) ^^^ 1)) ∧
        (∀ idx (hidx : idx < 5972), idx < 5860 →
          o9.val[idx]'(by rw [o9.property]; exact hidx) = out8.val[idx]'(by rw [out8.property]; exact hidx)) ⦄ := by
    unfold blincs.compact.CompactSigningKey.assemble_once_with_loop1
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hh1 : 7 ≤ s.2.2.val) (hh2 : s.2.2.val ≤ 14),
        s.2.1.val = leaf2.val / 2 ^ s.2.2.val ∧
        (∀ h (hlo : 7 ≤ h) (hhi : h < s.2.2.val),
          ((bytesToList s.1).drop (5748 + h * 16)).take 16 =
            htNodeSpec (deriveSkTreeSpec (bytesToList seed) compactShape4)
              (derivePSpec (bytesToList seed) compactShape4) 2 0 14 h ((leaf2.val / 2 ^ h) ^^^ 1)) ∧
        (∀ idx (hidx : idx < 5972), idx < 5860 →
          s.1.val[idx]'(by rw [s.1.property]; exact hidx) = out8.val[idx]'(by rw [out8.property]; exact hidx)))
      (measure := fun s => 14 - s.2.2.val)
    · intro ⟨cur, idx_up, h⟩ ⟨hh1, hh2, hup, hhi_auth, hlo_fr⟩
      dsimp only at hh1 hh2 hup hhi_auth hlo_fr
      unfold blincs.compact.CompactSigningKey.assemble_once_with_loop1.body
      by_cases hlt : h < vh2
      · simp only [hlt, ↓reduceIte, hN]; have hhv : h.val < 14 := by have : h.val < vh2.val := hlt; omega
        have hup_lt : idx_up.val < 2 ^ (14 - h.val) := by
          have hpow : 2 ^ h.val * 2 ^ (14 - h.val) = 16384 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hup]; exact Nat.div_lt_of_lt_mul (by omega)
        step as ⟨sib_i, _, hsib_bv⟩
        have hsib_v : sib_i.val = (leaf2.val / 2 ^ h.val) ^^^ 1 := by
          have h1 := congrArg BitVec.toNat hsib_bv
          rw [BitVec.toNat_xor] at h1
          change sib_i.val = idx_up.val ^^^ 1 at h1
          rw [h1, hup]
        have hsib_lt : sib_i.val < 2 ^ (14 - h.val) := by
          rw [hsib_v, ← hup]; exact nat_xor_one_lt_pow (by omega) hup_lt
        step with rust_heap_slot_spec vh2 h sib_i (by omega) (by omega) (by rw [hvh2]; exact hsib_lt) as ⟨hslot, hhslot⟩
        have hhslot_lt : hslot.val < 256 := by
          have : 2 ^ (14 - h.val) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14 - h.val ≤ 7)
          rw [hhslot, hvh2]; omega
        step as ⟨sib_nd, hsib_nd⟩
        step as ⟨sl, back, hsl, hback⟩
        step as ⟨i3, hi3⟩; step as ⟨woff, hwoff⟩
        have hwoff_v : woff.val = 5748 + h.val * 16 := by omega
        have hcur_len : cur.val.length = 5972 := cur.property
        step with rust_write_node16_spec sl woff sib_nd (by rw [hsl, hcur_len]; omega) as ⟨sl1, hlen1, hwr1, hfr1⟩
        step as ⟨idx_up1, hidx_up1⟩
        step as ⟨h1, hh1'⟩
        have hup1_v : idx_up1.val = leaf2.val / 2 ^ (h.val + 1) := by
          have hsh : idx_up1.val = idx_up.val >>> 1 := hidx_up1
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, hup, Nat.div_div_eq_div_mul, ← Nat.pow_succ] at hsh; exact hsh
        let cur1 := back sl1
        have hcur1_val : cur1.val = sl1.val := by
          simp only [cur1, hback]; exact Array.from_slice_val cur sl1 (by rw [hlen1, hsl, cur.property])
        refine ⟨⟨by omega, by omega, ?_, ?_, ?_⟩, by omega⟩
        · rw [hh1']; exact hup1_v
        · intro k hk1 hk2
          by_cases hkh : k = h.val
          · subst hkh
            have ht := slice_take16_eq_bytesToList (s := sl1) (off := woff.val) (node := sib_nd) (by rw [hlen1, hsl, hcur_len]; omega) hwr1
            have hcur1_bl : bytesToList cur1 = sliceToList sl1 := by unfold bytesToList sliceToList; rw [hcur1_val]
            rw [hcur1_bl, show 5748 + h.val * 16 = woff.val by omega, ht, hsib_nd]
            have hca := hcache h.val sib_i.val hh1 (by omega) hsib_lt
            have hidx_eq : hslot.val = 2 ^ (14 - h.val) + sib_i.val := by rw [hhslot, hvh2]
            simp only [hidx_eq, hsib_v] at hca ⊢
            exact hca
          · have hsame : ((bytesToList cur1).drop (5748 + k * 16)).take 16 =
                ((bytesToList cur).drop (5748 + k * 16)).take 16 := by
              apply array_preserve_drop_take cur cur1 woff.val (woff.val + 16) (5748 + k * 16) 16
                (by by_cases hlt' : k < h.val <;> omega)
              intro idx hidx hout
              have h1 := hfr1 idx (by rw [hsl, hcur_len]; exact hidx) hout
              simpa only [hcur1_val, hsl] using h1
            rw [hsame]; exact hhi_auth k hk1 (by omega)
        · intro idx hidx hlt_5860
          have h1 := hfr1 idx (by rw [hsl, hcur_len]; exact hidx) (Or.inl (by omega))
          have h2 : cur1.val[idx]'(by rw [cur1.property]; exact hidx) = cur.val[idx]'(by rw [cur.property]; exact hidx) := by
            simpa only [hcur1_val, hsl] using h1
          rw [h2]; exact hlo_fr idx hidx hlt_5860
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hh14 : h.val = 14 := by have : ¬ (h.val < vh2.val) := hlt; omega
        exact ⟨fun k hk1 hk2 => hhi_auth k hk1 (by omega), hlo_fr⟩
    · refine ⟨by rw [h7u_val], by rw [h7u_val]; decide, ?_, fun _ h1 h2 => by scalar_tac, fun _ _ _ => rfl⟩
      exact hsub_v
  step with hloop1 as ⟨out9, ho9_hi, ho9_fr⟩
  -- C1 check #2: `ct_eq_24 (compute_vk p self.cache[1] s4) self.vk`
  step as ⟨root_c, hroot_c⟩
  rw [compute_vk_with_bridge]
  step with BlincsEndToEndProof.rust_compute_vk_with_spec (toFlagBackend S.VerifyBackendInst) hS.verify_sound
    csk.sk.p root_c blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw as ⟨cvk, hcvk⟩
  have hcvk_match : bytesToList cvk = bytesToList csk.vk := by
    rw [hcvk, hP, hs4_bytes, hvk, hroot_c]
    have hca1 := hcache 14 0 (by decide) (by decide) (by decide)
    simp only [show 2 ^ (14 - 14) + 0 = 1 by decide] at hca1
    rw [hca1]; rfl
  have hct24 : S.VerifyBackendInst.ct_eq_24 cvk csk.vk ⦃ b => b = (bytesToList cvk == bytesToList csk.vk) ⦄ :=
    hS.verify_sound.ct_eq_24_spec cvk csk.vk
  step with hct24 as ⟨b_c2, hb_c2⟩
  have hb_c2_true : b_c2 = true := by rw [hb_c2, beq_iff_eq]; exact hcvk_match
  simp only [hb_c2_true, ↓reduceIte, bind_ok]
  apply wp_ok
  -- Assemble all 12 canonical slice predicates on `out9` via `array_preserve_drop_take`:
  have h5972 : (5972#usize).val = 5972 := rfl
  have hfr_o8_o9 : ∀ a len, a + len ≤ 5860 → ((bytesToList out9).drop a).take len = ((bytesToList out8).drop a).take len :=
    fun a len h => array_preserve_drop_take out8 out9 5860 5972 a len (Or.inl h) (fun idx hidx hc => by
      have : idx < 5860 := by omega
      exact ho9_fr idx hidx this)
  have hfr_o7_o8 : ∀ a len, a + len ≤ 4724 → ((bytesToList out8).drop a).take len = ((bytesToList out7).drop a).take len :=
    fun a len h => array_preserve_drop_take out7 out8 4724 5860 a len (Or.inl h) ho8_fr
  have hfr_o6_o7 : ∀ a len, a + len ≤ 3540 → ((bytesToList out7).drop a).take len = ((bytesToList out6).drop a).take len :=
    fun a len h => array_preserve_drop_take out6 out7 3540 4724 a len (Or.inl h) ho7_fr
  have hfr_o5_o6 : ∀ a len, a + len ≤ 2356 → ((bytesToList out6).drop a).take len = ((bytesToList out5).drop a).take len :=
    fun a len h => array_preserve_drop_take out5 out6 2356 3540 a len (Or.inl h) ho6_fr
  have hfr_o4_o5 : ∀ a len, a + len ≤ 68 → ((bytesToList out5).drop a).take len = ((bytesToList out4).drop a).take len :=
    fun a len h => array_preserve_drop_take out4 out5 68 2356 a len (Or.inl h) ho5_fr
  have hbl5 : bytesToList out5 = sliceToList sl1 := by unfold bytesToList sliceToList; rw [hout5_val]
  have hbl6 : bytesToList out6 = sliceToList sl3 := by unfold bytesToList sliceToList; rw [hout6_val]
  have hbl7 : bytesToList out7 = sliceToList sl6 := by unfold bytesToList sliceToList; rw [hout7_val]
  have hbl8 : bytesToList out8 = sliceToList sl8 := by unfold bytesToList sliceToList; rw [hout8_val]
  refine ⟨by simp [bytesToList, out9.property], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hfr_o8_o9 0 4 (by decide); rw [hfr_o7_o8 0 4 (by decide), hfr_o6_o7 0 4 (by decide),
      hfr_o5_o6 0 4 (by decide), hfr_o4_o5 0 4 (by decide)] at this
    simpa only [List.drop_zero] using this.trans ho4_sh
  · rw [hfr_o8_o9 4 32 (by decide), hfr_o7_o8 4 32 (by decide), hfr_o6_o7 4 32 (by decide),
      hfr_o5_o6 4 32 (by decide), hfr_o4_o5 4 32 (by decide), ho4_p, hP]
  · rw [hfr_o8_o9 36 32 (by decide), hfr_o7_o8 36 32 (by decide), hfr_o6_o7 36 32 (by decide),
      hfr_o5_o6 36 32 (by decide), hfr_o4_o5 36 32 (by decide), ho4_r]
  · intro i hi
    rw [hfr_o8_o9 (68 + i * 16) 16 (by omega), hfr_o7_o8 (68 + i * 16) 16 (by omega),
      hfr_o6_o7 (68 + i * 16) 16 (by omega), hfr_o5_o6 (68 + i * 16) 16 (by omega), hbl5]
    rw [hfors_sec i hi, hskTree, hj_eq, hfi_getD i hi]
  · intro i h hi hh
    rw [hfr_o8_o9 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega),
      hfr_o7_o8 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega),
      hfr_o6_o7 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega),
      hfr_o5_o6 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega), hbl5]
    rw [hfors_auth i h hi hh, hskTree, hP, hj_eq, hfi_getD i hi]
  · intro c hc
    rw [hfr_o8_o9 (2356 + c * 16) 16 (by omega), hfr_o7_o8 (2356 + c * 16) 16 (by omega),
      hfr_o6_o7 (2356 + c * 16) 16 (by omega), hbl6, show 2356 + c * 16 = off.val + c * 16 by omega]
    rw [hl0_wots c hc, hskTree, hP, hfors_root, hskTree, hP, hvh0_u8_v, htree0_v, hleaf0_v, hj_eq]
    simp
  · intro h hh
    rw [hfr_o8_o9 (3380 + h * 16) 16 (by omega), hfr_o7_o8 (3380 + h * 16) 16 (by omega),
      hfr_o6_o7 (3380 + h * 16) 16 (by omega), hbl6, show 3380 + h * 16 = off.val + 1024 + h * 16 by omega]
    rw [hl0_auth h hh, hskTree, hP, hvh0_u8_v, htree0_v, hleaf0_v, hj_eq]; simp
  · intro c hc
    rw [hfr_o8_o9 (3540 + c * 16) 16 (by omega), hfr_o7_o8 (3540 + c * 16) 16 (by omega),
      hbl7, show 3540 + c * 16 = off1.val + c * 16 by omega]
    rw [hl1_wots c hc, hskTree, hP, hl0_root, hskTree, hP, hvh0_u8_v, hvh1_u8_v, hleaf1_v, htree1_v, htree0_v, hj_eq]
    simp
  · intro h hh
    rw [hfr_o8_o9 (4564 + h * 16) 16 (by omega), hfr_o7_o8 (4564 + h * 16) 16 (by omega),
      hbl7, show 4564 + h * 16 = off1.val + 1024 + h * 16 by omega]
    rw [hl1_auth h hh, hskTree, hP, hvh1_u8_v, hleaf1_v, htree1_v, htree0_v, hj_eq]; simp
  · intro c hc
    rw [hfr_o8_o9 (4724 + c * 16) 16 (by omega), hbl8, show 4724 + c * 16 = off2.val + c * 16 by omega]
    rw [hl2_wots c hc, hskTree, hP, hl1_root, hskTree, hP, hvh1_u8_v, hvh2_u8_v, hsub_v, hloct_v, hleaf2_v, htree1_v, htree0_v, hj_eq]
    simp only [Nat.zero_mul, Nat.zero_add, show (2 : Nat) ^ 7 = 128 by decide, Nat.mul_comm _ 128, Nat.div_add_mod]
  · intro h hh
    by_cases h7 : h < 7
    · rw [hfr_o8_o9 (5748 + h * 16) 16 (by omega), hbl8, show 5748 + h * 16 = off2.val + 1024 + h * 16 by omega]
      rw [hl2_auth_lo h h7, hskTree, hP, hvh2_u8_v, hsub_v, hloct_v]
      have hidx_eq : leaf2.val / 128 * 2 ^ (7 - h) + ((leaf2.val % 128 / 2 ^ h) ^^^ 1) =
          (leaf2.val / 2 ^ h) ^^^ 1 := by
        have hpow : 128 = 2 ^ h * 2 ^ (7 - h) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hdiv : leaf2.val / 2 ^ h = leaf2.val / 128 * 2 ^ (7 - h) + leaf2.val % 128 / 2 ^ h := by
          have hdm := Nat.div_add_mod leaf2.val 128
          have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
          have hmul : 128 * (leaf2.val / 128) = 2 ^ h * (leaf2.val / 128 * 2 ^ (7 - h)) := by
            rw [hpow]; ring
          conv_lhs => rw [← hdm, hmul, Nat.mul_add_div hpos]
        have heven : (leaf2.val / 128 * 2 ^ (7 - h)) % 2 = 0 := by
          have h2 : 2 ^ (7 - h) = 2 * 2 ^ (7 - h - 1) := by
            rw [← Nat.pow_succ', show (7 - h - 1).succ = 7 - h by omega]
          rw [h2, ← Nat.mul_assoc, Nat.mul_comm (leaf2.val / 128) 2, Nat.mul_assoc]
          exact Nat.mul_mod_right 2 _
        rw [hdiv]
        have hxor_add : ∀ a b, a % 2 = 0 → (a + b) ^^^ 1 = a + (b ^^^ 1) := by
          intro a b ha
          by_cases hb : b % 2 = 0
          · rw [nat_xor_one_even _ (by omega), nat_xor_one_even _ hb]; omega
          · have hb1 : b % 2 = 1 := by omega
            rw [nat_xor_one_odd _ (by omega), nat_xor_one_odd _ hb1]; omega
        exact (hxor_add _ _ heven).symm
      rw [hidx_eq, hleaf2_v, htree1_v, htree0_v, hj_eq]
    · rw [ho9_hi h (by omega) hh, hleaf2_v, htree1_v, htree0_v, hj_eq]

/-- Shared post-preparation assembly + C1 + C2 self-verify theorem for `assemble_and_verify_with`:
    shared by BOTH one-pass `sign_into_with` AND two-pass streaming `finish_stream_sign_into_with`. -/
theorem rust_compact_assemble_and_verify_with_spec {T : Type _}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (seed : Array Std.U8 32#usize) (csk : blincs.compact.CompactSigningKey)
    (hcsk : CompactKeyValid seed csk)
    (opt_rand : Array Std.U8 32#usize) (ctx msg : List UInt8)
    (r x : Array Std.U8 32#usize) (out : Array Std.U8 5972#usize)
    (hctx : ctx.length ≤ 255)
    (hr_spec : bytesToList r = hprfSpec (deriveSkPrfSpec (bytesToList seed) compactShape4)
      (bytesToList opt_rand) ctx msg)
    (hx_spec : bytesToList x =
      deriveXSpec (derivePSpec (bytesToList seed) compactShape4)
        (blake3Keyed (deriveKMsgSpec (derivePSpec (bytesToList seed) compactShape4)
          (compactVkSpec (bytesToList seed))
          (hprfSpec (deriveSkPrfSpec (bytesToList seed) compactShape4)
            (bytesToList opt_rand) ctx msg) compactShape4 0)
          (ctxFrame ctx msg))
        (hprfSpec (deriveSkPrfSpec (bytesToList seed) compactShape4)
          (bytesToList opt_rand) ctx msg)) :
    blincs.compact.CompactSigningKey.assemble_and_verify_with S csk r x out ⦃ sig =>
      IsCanonicalCompactSig (bytesToList seed) (bytesToList opt_rand) ctx msg (bytesToList sig) ∧
      verifySpec (bytesToList csk.vk) ctx msg (bytesToList sig) = true ⦄ := by
  unfold blincs.compact.CompactSigningKey.assemble_and_verify_with
  step with rust_compact_assemble_once_with_spec S hS seed csk hcsk r x out
    as ⟨sig1, hlen1, hsh1, hp1, hr1, hfs1, hfa1, hw0, ha0, hw1, ha1, hw2, ha2⟩
  have hcanon : IsCanonicalCompactSig (bytesToList seed) (bytesToList opt_rand)
      ctx msg (bytesToList sig1) := by
    unfold IsCanonicalCompactSig; dsimp only
    rw [← hx_spec, ← hr_spec]
    exact ⟨hlen1, hsh1, hp1, hr1, hfs1, hfa1, hw0, ha0, hw1, ha1, hw2, ha2⟩
  have hverify_true : verifySpec (compactVkSpec (bytesToList seed)) ctx msg (bytesToList sig1) = true :=
    blincs_spec_roundtrip_complete (bytesToList seed) (bytesToList opt_rand) ctx msg (bytesToList sig1) hctx hcanon
  have hs_idx : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) sig1 () = ok (Array.to_slice sig1) := rfl
  have hs_bytes : sliceToList (Array.to_slice sig1) = bytesToList sig1 := by
    simp [sliceToList, bytesToList, Array.to_slice]
  have hparse : parseHeaderSpec (sliceToList (Array.to_slice sig1)) =
      some { shape := compactShapeSpec, eHi := 0,
             p := ((bytesToList sig1).drop 4).take 32,
             r := ((bytesToList sig1).drop 36).take 32 } := by
    rw [hs_bytes]
    unfold parseHeaderSpec
    rw [hlen1, hsh1, shapeFromBytes_compact]
    have hneq : ¬ (5972 ≠ compactShapeSpec.sigLen) := by rw [compactShapeSpec_sigLen]; decide
    have hnotehi : compactShapeSpec.hasEHi = false := rfl
    have hhdr : compactShapeSpec.headerLen = 68 := compactShapeSpec_headerLen
    simp only [show ¬ (5972 < 68) by decide, hneq, ↓reduceIte, hnotehi, Bool.false_and, Bool.false_eq_true, hhdr,
      show 68 - 64 = 4 by decide, show 68 - 32 = 36 by decide]
  have hvk_eq : vkCommit24 (((bytesToList sig1).drop 4).take 32)
      (reconstructRootSpec
        { shape := compactShapeSpec, eHi := 0,
          p := ((bytesToList sig1).drop 4).take 32,
          r := ((bytesToList sig1).drop 36).take 32 }
        (bytesToList x) (sliceToList (Array.to_slice sig1))) compactShape4 = bytesToList csk.vk := by
    rw [hs_bytes]
    have hvk_len : (compactVkSpec (bytesToList seed)).length = 24 := vkCommit24_length _ _ _
    have hv := hverify_true
    unfold verifySpec at hv
    have hparse' := hparse; rw [hs_bytes] at hparse'
    simp only [show ¬ (255 < ctx.length) by omega, ↓reduceIte, hparse'] at hv
    have hx_eq :
        thash32 (((bytesToList sig1).drop 4).take 32)
          (blake3Keyed
            (thash32 (((bytesToList sig1).drop 4).take 32)
              (List.take 28 (((bytesToList sig1).drop 36).take 32) ++
               List.take 24 (compactVkSpec (bytesToList seed)) ++
               compactShapeSpec.raw ++ storeLE32 (UInt32.ofNat 0))
              60 (UInt64.ofNat (tKdf 12 0)))
            (ctxFrame ctx msg) ++
           ((bytesToList sig1).drop 36).take 32)
          64 (UInt64.ofNat (tKdf 1 0)) = bytesToList x := by
      change deriveXSpec (((bytesToList sig1).drop 4).take 32)
          (blake3Keyed (deriveKMsgSpec (((bytesToList sig1).drop 4).take 32)
            (compactVkSpec (bytesToList seed)) (((bytesToList sig1).drop 36).take 32) compactShape4 0)
            (ctxFrame ctx msg))
          (((bytesToList sig1).drop 36).take 32) = bytesToList x
      rw [hp1, hr1, hr_spec, ← hx_spec]
    rw [hx_eq, List.take_of_length_le (by omega : (compactVkSpec (bytesToList seed)).length ≤ 24),
      ← hcsk.2.2.2.2.2.1] at hv
    exact beq_iff_eq.mp hv
  have hfin_ok : blincs.finalize_and_verify_sig_with S csk.vk x (Array.to_slice sig1) none = ok () :=
    (rust_finalize_and_verify_sig_with_spec S hS csk.vk x (Array.to_slice sig1) none).1
      ⟨(fun _ h => by cases h), ⟨_, hparse, hvk_eq⟩⟩
  rw [hs_idx]; simp only [bind_ok]; rw [hfin_ok]; simp only [bind_ok]; apply wp_ok
  rw [hcsk.2.2.2.2.2.1]
  exact ⟨hcanon, hverify_true⟩

/-- Parametric end-to-end signing theorem for `CompactSigningKey::sign_into_with`:
    for ANY sound `SignBackend S`, any `CompactKeyValid seed csk`, any `opt_rand`,
    any `ctx` (`≤ 255 B`), any `msg` (within BLAKE3 and `Usize` framing limits),
    and any initial output buffer `out`, `sign_into_with` succeeds without panicking
    (passing BOTH C1 cache/VK checks and C2 full post-sign self-verification!) and
    produces a canonical 5,972-byte signature satisfying `BlincsSpec.verifySpec = true`. -/
theorem rust_compact_sign_into_with_spec {T : Type _}
    (S : blincs.blincs_verify_kernels.SignBackend T) (hS : SignBackendSound S)
    (seed : Array Std.U8 32#usize) (csk : blincs.compact.CompactSigningKey)
    (hcsk : CompactKeyValid seed csk)
    (opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (out : Array Std.U8 5972#usize)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    blincs.compact.CompactSigningKey.sign_into_with S csk opt_rand ctx msg out ⦃ sig =>
      IsCanonicalCompactSig (bytesToList seed) (bytesToList opt_rand)
        (sliceToList ctx) (sliceToList msg) (bytesToList sig) ∧
      verifySpec (bytesToList csk.vk) (sliceToList ctx) (sliceToList msg) (bytesToList sig) = true ⦄ := by
  unfold blincs.compact.CompactSigningKey.sign_into_with
  have hraw : bytesToList blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14.raw = compactShape4 := by
    unfold blincs.blincs_verify.shape.Shape.VOLATILE_10_10_14 compactShape4 bytesToList; decide
  step with rust_prepare_sign_slice_with_spec S hS csk.sk csk.vk opt_rand ctx msg hctx hmsg hmsg_u
    as ⟨r, d_msg, x, hr, hd_msg, hx⟩
  have hr_spec : bytesToList r = hprfSpec (deriveSkPrfSpec (bytesToList seed) compactShape4)
      (bytesToList opt_rand) (sliceToList ctx) (sliceToList msg) := by
    rw [hr, hcsk.2.2.2.2.1]
  have hx_spec : bytesToList x =
      deriveXSpec (derivePSpec (bytesToList seed) compactShape4)
        (blake3Keyed (deriveKMsgSpec (derivePSpec (bytesToList seed) compactShape4)
          (compactVkSpec (bytesToList seed))
          (hprfSpec (deriveSkPrfSpec (bytesToList seed) compactShape4)
            (bytesToList opt_rand) (sliceToList ctx) (sliceToList msg)) compactShape4 0)
          (ctxFrame (sliceToList ctx) (sliceToList msg)))
        (hprfSpec (deriveSkPrfSpec (bytesToList seed) compactShape4)
          (bytesToList opt_rand) (sliceToList ctx) (sliceToList msg)) := by
    rcases hcsk with ⟨_, hsh, hP, _, hskPrf, hvk, _, _⟩
    rw [hx, hP, hvk, hsh, hraw, hskPrf]
  exact rust_compact_assemble_and_verify_with_spec S hS seed csk hcsk opt_rand
    (sliceToList ctx) (sliceToList msg) r x out (by simp [sliceToList, hctx]) hr_spec hx_spec

theorem rust_compact_sign_into_spec [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (seed : Array Std.U8 32#usize)
    (csk : blincs.compact.CompactSigningKey) (hcsk : CompactKeyValid seed csk)
    (opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (out : Array Std.U8 5972#usize)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    blincs.compact.CompactSigningKey.sign_into csk opt_rand ctx msg out ⦃ sig =>
      IsCanonicalCompactSig (bytesToList seed) (bytesToList opt_rand)
        (sliceToList ctx) (sliceToList msg) (bytesToList sig) ∧
      verifySpec (bytesToList csk.vk) (sliceToList ctx) (sliceToList msg) (bytesToList sig) = true ⦄ := by
  unfold blincs.compact.CompactSigningKey.sign_into
  exact rust_compact_sign_into_with_spec _ (rust_servil_sign_backend_sound hCore) seed csk hcsk opt_rand ctx msg out hctx hmsg hmsg_u

/-- **CROWN JEWEL #1 — End-to-End Rust Signer -> One-Shot Rust Verifier Round-Trip
    (INCLUDING live-extracted `crates/blincs-verify-kernels/src/servil.rs`!):**
    For EVERY single `Blake3CoreSignHost` satisfying `Blake3CoreSignSound` (the 14-hook
    functional contract for `blake3-servil-core 0.21.0`), ANY `seed`, `opt_rand`, `ctx`
    (`≤ 255 B`), `msg`, and initial buffer `out`, running
    `CompactSigningKey::from_seed` -> `CompactSigningKey::sign_into` -> `VerifyingKey::verify`
    succeeds with `Ok (Ok ())` (strictly standard Lean axioms)! -/
theorem rust_compact_sign_then_verify_roundtrip [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (seed opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (out : Array Std.U8 5972#usize)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    (do
      let csk ← blincs.compact.CompactSigningKey.from_seed seed
      let sig ← blincs.compact.CompactSigningKey.sign_into csk opt_rand ctx msg out
      blincs_verify.VerifyingKey.verify csk.vk ctx msg (Array.to_slice sig)) ⦃ res =>
      res = core.result.Result.Ok () ⦄ := by
  step with rust_compact_from_seed_spec hCore seed as ⟨csk, hcsk⟩
  step with rust_compact_sign_into_spec hCore seed csk hcsk opt_rand ctx msg out hctx hmsg hmsg_u as ⟨sig, _, hspec⟩
  exact WP.spec_mono (BlincsEndToEndProof.rust_verifying_key_verify_iff_spec hCore.verify csk.vk ctx msg (Array.to_slice sig) (by omega))
    (fun res hiff => hiff.mpr (by simpa [sliceToList, bytesToList] using hspec))

/-- **CROWN JEWEL #2 — End-to-End Rust Signer -> Streaming Rust Verifier Round-Trip
    (INCLUDING live-extracted `crates/blincs-verify-kernels/src/servil.rs`!):**
    For EVERY single sound `Blake3CoreSignHost`, ANY `seed`, `opt_rand`, `ctx` (`≤ 255 B`),
    `msg`, and ANY arbitrary chunk split `chunks` whose concatenation equals `sliceToList msg`,
    running `CompactSigningKey::from_seed` -> `CompactSigningKey::sign_into` -> streaming
    `VerifyingKey::verifier` -> `Verifier::update*` -> `Verifier::verify` succeeds with `Ok (Ok ())`! -/
theorem rust_compact_sign_then_streaming_verify_roundtrip [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (seed opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (chunks : List (Slice Std.U8)) (out : Array Std.U8 5972#usize)
    (hchunks : chunks.flatMap sliceToList = sliceToList msg)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    (do
      let csk ← blincs.compact.CompactSigningKey.from_seed seed
      let sig ← blincs.compact.CompactSigningKey.sign_into csk opt_rand ctx msg out
      let init ← blincs_verify.VerifyingKey.verifier csk.vk ctx (Array.to_slice sig)
      match init with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok v =>
        let v1 ← BlincsStreamingProof.feedVerifier v chunks
        blincs_verify.Verifier.verify v1) ⦃ res =>
      res = core.result.Result.Ok () ⦄ := by
  step with rust_compact_from_seed_spec hCore seed as ⟨csk, hcsk⟩
  step with rust_compact_sign_into_spec hCore seed csk hcsk opt_rand ctx msg out hctx hmsg hmsg_u as ⟨sig, _, hspec⟩
  have hlen_stream : 2 + ctx.val.length + (chunks.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1) := by
    rw [hchunks]; simp [sliceToList]; omega
  exact WP.spec_mono
    (BlincsStreamingProof.rust_verifying_key_streaming_verifier_iff_spec hCore.verify csk.vk ctx (Array.to_slice sig) chunks hlen_stream)
    (fun res hiff => hiff.mpr (by rw [hchunks]; simpa [sliceToList, bytesToList] using hspec))

end BlincsSignerProof
