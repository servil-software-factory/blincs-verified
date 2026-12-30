#!/usr/bin/env bash
# Live Charon + Aeneas extraction of the `#![no_std]` zero-alloc BLINCS signer
# (`CompactSigningKey::from_seed`, `from_seed_and_cache`, `cache_bytes`, `sign_into`,
# plus `VerifyingKey::verify`) AND the concrete `blincs_verify_kernels::servil` adapter
# (`Blake3ServilBackend` + `ServilStreamHasher`) from root `blincs` (default `#![no_std]`
# build, zero `pure-rust`), keeping ONLY the pinned `blake3_servil_core` (`0.21.0`)
# external boundary opaque (with its public `Mode` enum transparent).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$(cd "$SCRIPT_DIR/../.." && pwd)}"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR}"

CHARON="${CHARON:-$(command -v charon || true)}"
AENEAS="${AENEAS:-$(command -v aeneas || true)}"
if [[ -z "$CHARON" || -z "$AENEAS" ]]; then
  echo "ERROR: CHARON and AENEAS must be on PATH or set via env." >&2
  exit 2
fi

WORK="$(mktemp -d "${TMPDIR:-$HOME/tmp}/blincs_signer_extract_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

echo "=== [1/2] Charon extraction of blincs::CompactSigningKey + servil.rs (default no_std, opaque blake3_servil_core) ==="
(
  cd "$REPO_DIR"
  CARGO_HOME="${HOME}/.cargo" "$CHARON" cargo --preset=aeneas \
    --include "blincs_verify" \
    --include "blincs_verify_kernels" \
    --opaque "blake3_servil_core" \
    --include "blake3_servil_core::Mode" \
    --opaque "core::hint::black_box" \
    --start-from "blincs::compact::CompactSigningKey::from_seed" \
    --start-from "blincs::compact::CompactSigningKey::from_seed_with" \
    --start-from "blincs::compact::CompactSigningKey::from_seed_and_cache" \
    --start-from "blincs::compact::CompactSigningKey::from_seed_and_cache_with" \
    --start-from "blincs::compact::CompactSigningKey::verifying_key" \
    --start-from "blincs::compact::CompactSigningKey::cache_bytes" \
    --start-from "blincs::compact::CompactSigningKey::sign_into" \
    --start-from "blincs::compact::CompactSigningKey::sign_into_with" \
    --start-from "blincs::compact::CompactSigningKey::start_stream_sign_with" \
    --start-from "blincs::compact::CompactSigningKey::stream_sign_pass2_with" \
    --start-from "blincs::compact::CompactSigningKey::finish_stream_sign_into_with" \
    --start-from "blincs::compact::CompactSigningKey::assemble_once_with" \
    --start-from "blincs::params::SecretKey::derive_with" \
    --start-from "blincs::params::SecretKey::derive_salt_slice_with" \
    --start-from "blincs::params::ct_eq_bytes" \
    --start-from "blincs::params::validate_host_shape" \
    --start-from "blincs::finalize_and_verify_sig_with" \
    --start-from "blincs::content::prepare_sign_slice_with" \
    --start-from "blincs::content::StreamSignPass1::new_with" \
    --start-from "blincs::content::StreamSignPass1::update" \
    --start-from "blincs::content::StreamSignPass1::into_pass2" \
    --start-from "blincs::content::StreamSignPass2::update" \
    --start-from "blincs::content::StreamSignPass2::finalize" \
    --start-from "blincs::few_time::fors_sign_compact_with" \
    --start-from "blincs::one_time::wots_pk_single_with" \
    --start-from "blincs::one_time::wots_sign_capture_with" \
    --start-from "blincs_verify::VerifyingKey::verifier" \
    --start-from "blincs_verify::Verifier::update" \
    --start-from "blincs_verify::Verifier::verify" \
    --dest-file "$WORK/blincs_signer.llbc" \
    -- -p blincs --no-default-features --offline
)

echo "=== [2/2] Aeneas Lean translation -> $OUT_DIR/BlincsSigner/{Types,Funs}.lean ==="
mkdir -p "$WORK/out" "$OUT_DIR/BlincsSigner"
"$AENEAS" -backend lean -use-lean-modules false -split-files -dest "$WORK/out" "$WORK/blincs_signer.llbc"

# Aeneas derives global `instDiscriminant*Isize` instances from `@[discriminant isize]`
# on `blake3_servil_core::Mode` and `blincs_verify::VerifyError` in both
# `BlincsVerify/Types.lean` and `BlincsSigner/Types.lean`. Because `BlincsSigner` imports
# `BlincsVerify`, stripping the duplicate attributes on the signer copy avoids Lean global
# instance name clashes; no extracted code reads either enum's integer discriminant.
python3 - "$WORK/out/Types.lean" "$OUT_DIR/BlincsSigner/Types.lean" "$WORK/out/Funs.lean" "$OUT_DIR/BlincsSigner/Funs.lean" "$SCRIPT_DIR/BlincsSigner/TypesExternal.lean" "$SCRIPT_DIR/BlincsSigner/FunsExternal.lean" <<'PY'
import re, sys
src_types, dst_types, src_funs, dst_funs, ext_types, ext_funs = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6]
ttxt = open(src_types, encoding="utf-8").read()
for rtype in ("blake3_servil_core::Mode", "blincs_verify::VerifyError"):
    disc_needle = f'@[discriminant isize, rust_type "{rtype}"]\n'
    if ttxt.count(disc_needle) != 1:
        print(f"ERROR: expected 1 {disc_needle!r} in {src_types}, found {ttxt.count(disc_needle)}", file=sys.stderr)
        sys.exit(1)
    ttxt = ttxt.replace(disc_needle, f'@[rust_type "{rtype}"]\n', 1)
open(dst_types, "w", encoding="utf-8").write(ttxt)
txt = open(src_funs, encoding="utf-8").read()
needle = "namespace blincs\n"
if txt.count(needle) != 1:
    print(f"ERROR: expected 1 {needle!r} in {src_funs}, found {txt.count(needle)}", file=sys.stderr)
    sys.exit(1)
out = txt.replace(
    needle,
    "set_option linter.concreteInstances false\n" + needle + "\nvariable [Blake3CoreSignHost]\n",
    1,
)
open(dst_funs, "w", encoding="utf-8").write(out)

for p in (dst_types, dst_funs, ext_types, ext_funs):
    t = open(p, encoding="utf-8").read()
    axioms = re.findall(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|opaque)\s+.*$", t)
    sorries = re.findall(r"(?m)^\s*(?:sorry|admit)\b.*$|@\[implemented_by|\bnative_decide\b", t)
    ext_insts = re.findall(r"(?m)^\s*(?:(?:private|local|scoped)\s+)*instance\b.*$", t) if p in (ext_types, ext_funs) else []
    defs = re.findall(r"(?m)^def\s+", t)
    print(f"Checked {p}: {len(defs)} defs, {len(axioms)} axioms/opaques, {len(sorries)} sorry/admit/unsafe-attr, {len(ext_insts)} ext-instances")
    for a in axioms + sorries + ext_insts:
        print("  FORBIDDEN:", a)
    if axioms or sorries or ext_insts:
        sys.exit(1)
    if p in (dst_types, dst_funs):
        bad_defs = re.findall(r"(?m)^def\s+\n?\s*blake3_servil_core\.", t)
        if bad_defs:
            print(f"ERROR: unexpected blake3_servil_core def in {p}: {bad_defs}", file=sys.stderr)
            sys.exit(1)
funs_txt = open(dst_funs, encoding="utf-8").read()
for must in ("Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.hash_d_salt_framed",
             "Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.wots_prf_64",
             "Blake3ServilBackend.Insts.Blincs_verify_kernelsSignBackend.wots_chains_64_step4",
             "ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.new_keyed",
             "ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.update",
             "ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.finalize"):
    if must not in funs_txt:
        print(f"ERROR: expected live-extracted servil.rs symbol {must} missing in {dst_funs}!", file=sys.stderr)
        sys.exit(1)
print("PASS: 0 axioms/opaques/sorry in extracted + external files, servil.rs (incl. ServilStreamHasher) live-extracted transparently!")
PY
