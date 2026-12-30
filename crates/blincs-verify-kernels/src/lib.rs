//! Safe `#![no_std]` leaf BLAKE3 backend for `blincs-verify` (`#![forbid(unsafe_code)]`).
//!
//! [`DefaultVerifyBackend`] is [`servil::Blake3ServilBackend`] and [`DefaultStreamHasher`] is
//! [`servil::ServilStreamHasher`], delegating 100% of BLAKE3 primitives directly to
//! `blake3-servil-core` (`0.21.0`, zero custom C/ASM).
//!
//! # Do Not Re-Implement `PureBackend` or Portable Rust Fallbacks
//!
//! This crate previously carried a pure-Rust `PureBackend` / `PureStreamHasher` and a `pure-rust`
//! Cargo feature. They were intentionally deleted and **must not be re-introduced**:
//! - Per the Servil Software Factory Manual (Chapter 2: *never fall back — do it in the one and
//!   only best way, or fail-stop; define contracts to have the minimum number of useful modes*),
//!   `blake3-servil-core` runs its assembly kernels on supported targets or refuses
//!   unlisted targets at build time, with zero portable Rust fallback.
//! - Formal verification in `verify/lean/` does not need a shipped pure-Rust fallback: Charon +
//!   Aeneas extracts `blincs-verify`, `blincs`, and `blincs_verify_kernels::servil` directly on
//!   the default `#![no_std]` build, proving all 28 `servil.rs` methods (`VerifyBackend`,
//!   `SignBackend`, and `StreamHasher`) against `Blake3CoreVerifySound` / `Blake3CoreSignSound`
//!   (with constructive non-vacuity witnesses inside Lean and mathematical equivalence to
//!   verbatim upstream `c2sp/BLAKE3/Blake3.lean`).

#![no_std]
#![forbid(unsafe_code)]

pub mod servil;

pub type DefaultVerifyBackend = servil::Blake3ServilBackend;
pub type DefaultStreamHasher = servil::ServilStreamHasher;

/// Minimal parametric cryptographic backend contract for `blincs-verify`.
///
/// Every method corresponds to an exact 7-round stock BLAKE3 compression (or fixed-arity batch of
/// independent compressions). Lean 4.36.0 proves `VerifyingKey::verify` correct for ANY `B`
/// satisfying this contract and discharges it for live-extracted [`servil::Blake3ServilBackend`]
/// against the `Blake3CoreVerifySound` contract for pinned `blake3-servil-core 0.21.0` (see
/// `verify/README.md` for the exact cross-crate verification boundary).
pub trait VerifyBackend {
    fn thash16_in16(key: &[u8; 32], input: &[u8; 16], counter: u64) -> [u8; 16];
    fn thash16_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 16];
    fn thash16_in48(key: &[u8; 32], input: &[u8; 48], counter: u64) -> [u8; 16];
    fn thash16_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 16];
    fn thash32_in60(key: &[u8; 32], input: &[u8; 60], counter: u64) -> [u8; 32];
    fn thash32_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 32];
    fn vk_commit_24(p: &[u8; 32], root: &[u8; 16], shape4: [u8; 4]) -> [u8; 24];
    fn ct_eq_24(a: &[u8; 24], b: &[u8; 24]) -> bool;

    fn thash16_in16_x11(key: &[u8; 32], inputs: &[[u8; 16]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11];
    fn thash16_in32_x11(key: &[u8; 32], inputs: &[[u8; 32]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11];
    fn thash16_in16_x22(key: &[u8; 32], inputs: &[[u8; 16]; 22], ctrs: &[u64; 22]) -> [[u8; 16]; 22];
    fn thash16_in16_x23(key: &[u8; 32], inputs: &[[u8; 16]; 23], ctrs: &[u64; 23]) -> [[u8; 16]; 23];
    fn thash16_quad64_x16(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 16]) -> [[u8; 16]; 16];
    fn thash16_quad16_x4(key: &[u8; 32], mid16: &[[u8; 16]; 16], ctrs: &[u64; 4]) -> [[u8; 16]; 4];

    fn hash_d_msg_framed(k_msg: &[u8; 32], ctx: &[u8], msg: &[u8]) -> [u8; 32];
}

/// Parametric incremental keyed BLAKE3 streaming hasher contract for `Verifier`.
pub trait StreamHasher {
    fn new_keyed(key: &[u8; 32]) -> Self;
    fn update(&mut self, input: &[u8]);
    fn finalize(&self) -> [u8; 32];
}

/// Minimal parametric cryptographic backend contract extending [`VerifyBackend`] for `#![no_std]`
/// BLINCS signing (`CompactSigningKey`: key derivation, `Hedged-1-NMAC` `HPRF`, `FORS` signing,
/// `WOTS-MT` signing, and C1/C2/C3 integrity checks).
pub trait SignBackend: VerifyBackend {
    fn thash32_in4(key: &[u8; 32], input: &[u8; 4], counter: u64) -> [u8; 32];
    fn thash32_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 32];
    fn thash32_in36(key: &[u8; 32], input: &[u8; 36], counter: u64) -> [u8; 32];
    fn hash_d_salt_framed(k_in: &[u8; 32], ctx: &[u8], msg: &[u8]) -> [u8; 32];
    fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool;

    fn fors_prf_4(sk_tree: &[u8; 32], base_ctr: u64) -> [[u8; 16]; 4];
    fn fors_leaves_4(p: &[u8; 32], raw4: &[[u8; 16]; 4], base_ctr: u64) -> [[u8; 16]; 4];
    fn wots_prf_64(sk_tree: &[u8; 32], base_ctr: u64) -> [[u8; 16]; 64];
    fn wots_chains_64_step1(p: &[u8; 32], cur: &[[u8; 16]; 64], base_ctr: u64) -> [[u8; 16]; 64];
    fn wots_chains_64_step4(p: &[u8; 32], raw: &[[u8; 16]; 64], base_ctr: u64) -> [[u8; 16]; 64];
}
