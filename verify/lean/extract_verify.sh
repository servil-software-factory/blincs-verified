#!/usr/bin/env bash
# Live Charon + Aeneas extraction of the actual flagship `VerifyingKey::verify()`
# AND the concrete `blincs_verify_kernels::servil` adapter (`Blake3ServilBackend`,
# `ServilStreamHasher`) directly from `crates/blincs-verify` + `crates/blincs-verify-kernels`
# (default `#![no_std]` build, zero `pure-rust` fallback), keeping ONLY the pinned
# `blake3_servil_core` (`0.21.0`) external boundary opaque (with its public `Mode` enum
# transparent).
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

WORK="$(mktemp -d "${TMPDIR:-$HOME/tmp}/blincs_flagship_extract_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

echo "=== [1/2] Charon extraction of blincs_verify + blincs_verify_kernels::servil (default no_std, opaque blake3_servil_core) ==="
(
  cd "$REPO_DIR"
  CARGO_HOME="${HOME}/.cargo" "$CHARON" cargo --preset=aeneas \
    --include "blincs_verify_kernels" \
    --opaque "blake3_servil_core" \
    --include "blake3_servil_core::Mode" \
    --opaque "core::hint::black_box" \
    --start-from "blincs_verify::VerifyingKey::verify" \
    --start-from "blincs_verify::VerifyingKey::verifier" \
    --start-from "blincs_verify::Verifier::update" \
    --start-from "blincs_verify::Verifier::verify" \
    --start-from "blincs_verify::verified_path::verify_with_backend" \
    --start-from "blincs_verify::verified_path::verify_parsed_from_d_msg_with" \
    --start-from "blincs_verify::verified_path::VerifierState::new_with" \
    --start-from "blincs_verify::verified_path::VerifierState::update" \
    --start-from "blincs_verify::verified_path::VerifierState::verify_with" \
    --start-from "blincs_verify::coding::wots_mt_unrank" \
    --start-from "blincs_verify::coding::encode_base32_24" \
    --start-from "blincs_verify::coding::decode_base32_24_bytes" \
    --start-from "blincs_verify::quorum::Threshold::required_weight" \
    --start-from "blincs_verify::quorum::Threshold::meets" \
    --start-from "blincs_verify::quorum::Threshold::can_reach" \
    --start-from "blincs_verify::quorum::verify_quorum_flat" \
    --start-from "blincs_verify::quorum::verify_quorum_flat_with" \
    --start-from "blincs_verify::quorum::verify_batch_flat" \
    --start-from "blincs_verify::quorum::verify_batch_flat_with" \
    --start-from "blincs_verify::shape::Shape::from_bytes" \
    --start-from "blincs_verify::shape::t_wots_prf" \
    --start-from "blincs_verify::shape::t_fors_prf" \
    --start-from "blincs_verify::shape::t_fors_node" \
    --start-from "blincs_verify::shape::t_kdf" \
    --dest-file "$WORK/blincs_verify.llbc" \
    -- -p blincs-verify --no-default-features --offline
)

echo "=== [2/2] Aeneas Lean translation -> $OUT_DIR/BlincsVerify/{Types,Funs}.lean ==="
mkdir -p "$WORK/out" "$OUT_DIR/BlincsVerify"
"$AENEAS" -backend lean -use-lean-modules false -split-files -dest "$WORK/out" "$WORK/blincs_verify.llbc"

cp "$WORK/out/Types.lean" "$OUT_DIR/BlincsVerify/Types.lean"
python3 - "$WORK/out/Funs.lean" "$OUT_DIR/BlincsVerify/Funs.lean" "$OUT_DIR/BlincsVerify/Types.lean" "$SCRIPT_DIR/BlincsVerify/TypesExternal.lean" "$SCRIPT_DIR/BlincsVerify/FunsExternal.lean" <<'PY'
import re, sys
src_funs, dst_funs, dst_types, ext_types, ext_funs = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]
txt = open(src_funs, encoding="utf-8").read()
needle = "namespace blincs_verify\n"
if txt.count(needle) != 1:
    print(f"ERROR: expected 1 {needle!r} in {src_funs}, found {txt.count(needle)}", file=sys.stderr)
    sys.exit(1)
out = txt.replace(
    needle,
    "set_option linter.concreteInstances false\n" + needle + "\nvariable [Blake3CoreVerifyHost]\n",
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
        # Ensure NO internal blake3_servil_core function body was pulled into Funs.lean
        bad_defs = re.findall(r"(?m)^def\s+\n?\s*blake3_servil_core\.", t)
        if bad_defs:
            print(f"ERROR: unexpected blake3_servil_core def in {p}: {bad_defs}", file=sys.stderr)
            sys.exit(1)
funs_txt = open(dst_funs, encoding="utf-8").read()
for must in ("Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.hash_d_msg_framed",
             "Blake3ServilBackend.Insts.Blincs_verify_kernelsVerifyBackend.vk_commit_24",
             "ServilStreamHasher.Insts.Blincs_verify_kernelsStreamHasher.new_keyed"):
    if must not in funs_txt:
        print(f"ERROR: expected live-extracted servil.rs symbol {must} missing in {dst_funs}!", file=sys.stderr)
        sys.exit(1)
print("PASS: 0 axioms/opaques/sorry in extracted + external files, servil.rs live-extracted transparently!")
PY
