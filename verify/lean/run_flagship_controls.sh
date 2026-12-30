#!/usr/bin/env bash
# Live planted Rust source fault controls for the flagship `blincs_verify` + `CompactSigningKey` +
# `crates/blincs-verify-kernels/src/servil.rs` Lean 4 proofs.
#
# For each of 30 realistic cryptographic bugs injected into a disposable copy of
# `crates/blincs-verify`, `crates/blincs-verify-kernels`, and `src/`, this script runs:
#   1. Live Charon -> Aeneas extraction (`extract_verify.sh` or `extract_signer.sh`) on the mutated Rust crate
#   2. Lean 4.36.0 compilation of the extracted module + target proof chain
#   3. Asserts the extracted module compiles and the Lean proof REJECTS the mutated Rust code.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$(cd "$SCRIPT_DIR/../.." && pwd)}"
LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"

if [[ -z "${AENEAS_ROOT:-}" ]]; then
  echo "ERROR: AENEAS_ROOT must point to the Aeneas Lean backend directory." >&2
  exit 2
fi
if ! command -v charon >/dev/null 2>&1 || ! command -v aeneas >/dev/null 2>&1; then
  echo "ERROR: charon and aeneas must be on PATH." >&2
  exit 2
fi

AENEAS_LP="${AENEAS_ROOT}/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/batteries/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/Qq/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/aesop/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/proofwidgets/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/importGraph/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/LeanSearchClient/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/plausible/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/mathlib/.lake/build/lib/lean"

SCRATCH_BASE="${TMPDIR:-$HOME/tmp}"
mkdir -p "$SCRATCH_BASE"
WORK="$(mktemp -d "${SCRATCH_BASE}/blincs_flagship_controls_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

cat > "$WORK/check_thm_line.lean" <<'LEANEOF'
import Lean
open Lean

def posLe (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column ≤ b.column)

def posLt (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column < b.column)

def parsePos? (s : String) : Option Position :=
  match s.splitOn ":" with
  | [l, c] => match l.toNat?, c.toNat? with
    | some ln, some col => some { line := ln, column := col }
    | _, _ => none
  | _ => none

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modName := args[0]!.toName
  let env ← importModules #[{ module := modName }] {}
  let some modIdx := env.getModuleIdx? modName
    | throw (IO.userError s!"module {modName} not found")
  let consts := env.header.moduleData[modIdx.toNat]!.constNames
  let mut ranges : Array (Position × Position × Name) := #[]
  for n in consts do
    if let some (.thmInfo _) := env.find? n then
      if let some r := declRangeExt.find? env n then
        ranges := ranges.push (r.range.pos, r.range.endPos, n)
  for tok in args.drop 1 do
    let some p := parsePos? tok
      | throw (IO.userError s!"invalid line:col {tok}")
    match ranges.find? (fun (s, e, _) => posLe s p && posLt p e) with
    | some (_, _, n) => IO.println s!"{tok}=thm:{n}"
    | none => IO.println s!"{tok}=not-thm"
LEANEOF

# Controls: id ~ rel_rust_file ~ old_snippet ~ new_snippet ~ proof_chain_csv ~ desc ~ kind(verify|signer)
CONTROLS=(
  "ctrl1_ctx_len_bypass~crates/blincs-verify/src/shape.rs~pub const MAX_CTX_LEN: usize = 255;~pub const MAX_CTX_LEN: usize = 256;~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof~MAX_CTX_LEN 255->256 framing bypass~verify"
  "ctrl2_tweak_domain_sep~crates/blincs-verify/src/shape.rs~pub const T_K_MSG: u64 = t_kdf(0xC, 0);~pub const T_K_MSG: u64 = t_kdf(0xD, 0);~BackendContract,ShapeAndTweaksProof~T_K_MSG domain tag 0xC->0xD~verify"
  "ctrl3_shape_version~crates/blincs-verify/src/shape.rs~if ver != 1 {~if ver > 1 {~BackendContract,ShapeAndTweaksProof~Shape::from_bytes accepts version 0~verify"
  "ctrl4_wots_pascal~crates/blincs-verify/src/coding.rs~const INIT_C0: u64 = comb_u64(63, 23);~const INIT_C0: u64 = comb_u64(63, 22);~BackendContract,ShapeAndTweaksProof,CodingProof~WOTS-MT Pascal INIT_C0 C(63,23)->C(63,22)~verify"
  "ctrl5_wots_wave4_step~crates/blincs-verify/src/verified_path.rs~w_ctr[i4] = wots_ctr(ch_base, b4[i4], 3);~w_ctr[i4] = wots_ctr(ch_base, b4[i4], 2);~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof~wots_wave4 step counter 3->2~verify"
  "ctrl6_base32_pad_malleability~crates/blincs-verify/src/coding.rs~if !valid || (bit_buf & 0x7) != 0 {~if !valid || (bit_buf & 0x3) != 0 {~BackendContract,Base32Proof~Base32 trailing 3-bit canonical pad check weakened (0x7->0x3)~verify"
  "ctrl7_threshold_strict_two_thirds~crates/blincs-verify/src/quorum.rs~Some(2 * q + (2 * r) / 3 + 1)~Some(2 * q + (2 * r) / 3 + 2)~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof,QuorumAndBatchProof~StrictTwoThirds BFT quorum off-by-one (+1->+2)~verify"
  "ctrl8_quorum_dup_signer_replay~crates/blincs-verify/src/quorum.rs~seen[signer_index] = true;~seen[signer_index] = false;~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof,QuorumAndBatchProof~Quorum duplicate-signer replay protection disabled (seen never marked)~verify"
  "ctrl9_quorum_short_circuit_wrong_reject~crates/blincs-verify/src/quorum.rs~                    } else if !threshold.can_reach(tally.valid_weight + tally.remaining_weight, total_weight) {~                    } else if !threshold.can_reach(tally.valid_weight, total_weight) {~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof,QuorumAndBatchProof~Quorum short-circuit drops remaining_weight (false reject)~verify"
  "ctrl10_stream_ctx_prefix_tag~crates/blincs-verify/src/verified_path.rs~let prefix = [0x00u8, ctx.len() as u8];~let prefix = [0x01u8, ctx.len() as u8];~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof,StreamingVerifierProof~Streaming VerifierState mutates 0x00 framing domain byte to 0x01~verify"
  "ctrl11_signer_c1_cache_gate_bypass~src/compact.rs~if !ok || !B::ct_eq_24(&derived_vk, verifying_key.as_bytes()) {~if !ok || !B::ct_eq_24(verifying_key.as_bytes(), verifying_key.as_bytes()) {~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~CompactSigningKey C1 cache commitment gate bypassed~signer"
  "ctrl12_signer_cache_internal_link_bypass~src/compact.rs~if !B::ct_eq_16(&cache[parent_slot], &expected) {~if !B::ct_eq_16(&cache[parent_slot], &cache[parent_slot]) {~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~CompactSigningKey 127-link upper-tree cache integrity check bypassed~signer"
  "ctrl13_signer_wots_cut_off_by_one~src/one_time.rs~if v[c0] == 4 {~if v[c0] == 3 {~SignerBridge,SignerBackendProof,SignerCoreProof~WOTS_SignCapture step-0 cut v[c0]==4 mutated to 3~signer"
  "ctrl14_signer_fors_sibling_xor_dropped~src/few_time.rs~if u == ((target >> h) ^ 1) {~if u == (target >> h) {~SignerBridge,SignerBackendProof,SignerCoreProof~FORS merkle_push_fors sibling XOR ^1 dropped~signer"
  "ctrl15_signer_kdf_sk_tree_tag~src/params.rs~let sk_tree = B::thash32_in36(&master_seed, &p_s4, T_SK_TREE);~let sk_tree = B::thash32_in36(&master_seed, &p_s4, T_SK_TREE ^ T_SK_TREE ^ T_SK_PRF);~SignerBridge,SignerBackendProof,SignerCoreProof~SecretKey::derive_with collapses T_SK_TREE onto T_SK_PRF~signer"
  "ctrl16_signer_glitch_double_exec_bypass~src/lib.rs~if !ct_eq_bytes(sig, other) {~if false && !ct_eq_bytes(sig, other) {~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~Shared pre-release gate glitch-hardening double-execution check bypassed~signer"
  "ctrl17_signer_stream_toctou_bypass~src/content.rs~if self.len1 != self.len2 || !ct_eq_bytes(&self.d_salt1, &d_salt2) {~if self.len1 != self.len2 || !ct_eq_bytes(&self.d_salt1, &self.d_salt1) {~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof,StreamingSignerProof~Streaming signer pass-1/pass-2 TOCTOU D_salt check bypassed~signer"
  "ctrl18_signer_stream_msg_prefix_tag~src/content.rs~let msg_prefix = [0x00u8, ctx.len() as u8];~let msg_prefix = [0x01u8, ctx.len() as u8];~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof,StreamingSignerProof~Streaming signer D_msg 0x00 framing domain byte mutated to 0x01~signer"
  "ctrl19_host_validate_volatile_bypass~src/params.rs~if shape.has_e_hi() {~if false && shape.has_e_hi() {~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof,StreamingSignerProof~Host SigningKey validate_host_shape allows non-Volatile has_e_hi=true~signer"
  "ctrl20_shared_prerelease_gate_bypass~src/lib.rs~B::ct_eq_24(&candidate_vk, vk)~true~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~Shared all-shape pre-release VerifyCore gate bypassed~signer"
  "ctrl21_servil_vk_domain~crates/blincs-verify-kernels/src/servil.rs~const VK_DOMAIN: [u8; 12] = *b\"BLINCS-VK-v1\";~const VK_DOMAIN: [u8; 12] = *b\"BLINCS-VK-v2\";~BackendContract,ServilVerifyProof~servil.rs VK_DOMAIN tag v1->v2~verify"
  "ctrl22_servil_ct_eq_24_trunc~crates/blincs-verify-kernels/src/servil.rs~while i < 24 {~while i < 23 {~BackendContract,ServilVerifyProof~servil.rs ct_eq_24 truncates comparison loop (24->23)~verify"
  "ctrl23_servil_d_msg_short_domain~crates/blincs-verify-kernels/src/servil.rs~blk[0] = 0x00;~blk[0] = 0x01;~BackendContract,ServilVerifyProof~servil.rs hash_d_msg_framed <=64B fast path mutates 0x00 domain byte to 0x01~verify"
  "ctrl24_servil_d_salt_mid_domain~crates/blincs-verify-kernels/src/servil.rs~buf[8] = 0x00;~buf[8] = 0x01;~SignerBridge,SignerBackendProof,ServilSignerProof~servil.rs hash_d_salt_framed <=1024B path mutates 0x00 domain byte to 0x01~signer"
  "ctrl25_servil_wots_step4_count~crates/blincs-verify-kernels/src/servil.rs~Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(raw, base_ctr, 4, 4, &mut out);~Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(raw, base_ctr, 4, 3, &mut out);~SignerBridge,SignerBackendProof,ServilSignerProof~servil.rs wots_chains_64_step4 step count mutated 4->3~signer"
  "ctrl26_servil_fors_prf_ctr~crates/blincs-verify-kernels/src/servil.rs~Compressor::new(Mode::Keyed(sk_tree)).on_this_core().compress_counter_range(&[], base_ctr, &mut pairs[..2]);~Compressor::new(Mode::Keyed(sk_tree)).on_this_core().compress_counter_range(&[], base_ctr ^ 1, &mut pairs[..2]);~SignerBridge,SignerBackendProof,ServilSignerProof~servil.rs fors_prf_4 counter base_ctr mutated to base_ctr ^ 1~signer"
  "ctrl27_servil_d_salt_long_domain~crates/blincs-verify-kernels/src/servil.rs~        h.update(&[0u8, 0, 0, 0, 0, 0, 0, 0, 0x00, ctx.len() as u8]);~        h.update(&[0u8, 0, 0, 0, 0, 0, 0, 0, 0x01, ctx.len() as u8]);~SignerBridge,SignerBackendProof,ServilSignerProof~servil.rs hash_d_salt_framed >1024B streaming path mutates 0x00 domain byte to 0x01~signer"
  "ctrl28_servil_d_msg_mid_domain~crates/blincs-verify-kernels/src/servil.rs~            buf[0] = 0x00;~            buf[0] = 0x01;~BackendContract,ServilVerifyProof~servil.rs hash_d_msg_framed <=1024B TreeHasher path mutates 0x00 domain byte to 0x01~verify"
  "ctrl29_servil_d_msg_long_domain~crates/blincs-verify-kernels/src/servil.rs~        h.update(&[0x00, ctx.len() as u8]);~        h.update(&[0x01, ctx.len() as u8]);~BackendContract,ServilVerifyProof~servil.rs hash_d_msg_framed >1024B streaming path mutates 0x00 domain byte to 0x01~verify"
  "ctrl30_servil_stream_hasher_update~crates/blincs-verify-kernels/src/servil.rs~        self.0.update(input);~        self.0.update(&[]);~SignerBridge,SignerBackendProof,ServilSignerProof~servil.rs ServilStreamHasher::update drops input slice~signer"
)

run_one_control() {
  local spec="$1"
  IFS='~' read -r cid relfile old_s new_s chain desc kind <<< "$spec"
  local cdir="$WORK/$cid"
  local rdir="$cdir/repo"
  local ldir="$cdir/lean"
  mkdir -p "$rdir/crates" "$ldir/BlincsVerify" "$ldir/BlincsSigner"

  cp "$REPO_DIR/Cargo.toml" "$rdir/Cargo.toml"
  cp "$REPO_DIR/Cargo.lock" "$rdir/Cargo.lock"
  cp -R "$REPO_DIR/src" "$rdir/src"
  cp -R "$REPO_DIR/crates/blincs-verify" "$rdir/crates/blincs-verify"
  cp -R "$REPO_DIR/crates/blincs-verify-kernels" "$rdir/crates/blincs-verify-kernels"

  python3 - "$rdir/$relfile" "$old_s" "$new_s" <<'PY'
import sys
path, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
txt = open(path, encoding="utf-8").read()
cnt = txt.count(old)
if cnt != 1:
    print(f"ERROR: expected 1 match for {old!r} in {path}, found {cnt}", file=sys.stderr)
    sys.exit(2)
open(path, "w", encoding="utf-8").write(txt.replace(old, new, 1))
PY

  local extract_script="$SCRIPT_DIR/extract_verify.sh"
  local base_mods=()
  if [[ "$kind" == "signer" ]]; then
    extract_script="$SCRIPT_DIR/extract_signer.sh"
    cp "$SCRIPT_DIR"/BlincsVerify/*.olean "$ldir/BlincsVerify/"
    cp "$SCRIPT_DIR"/BlincsFlagshipVerify.olean "$SCRIPT_DIR"/BlincsSpec.olean \
       "$SCRIPT_DIR"/BackendContract.olean "$SCRIPT_DIR"/ServilVerifyProof.olean \
       "$SCRIPT_DIR"/ShapeAndTweaksProof.olean \
       "$SCRIPT_DIR"/CodingProof.olean "$SCRIPT_DIR"/EndToEndFlagshipProof.olean \
       "$SCRIPT_DIR"/Base32Proof.olean "$SCRIPT_DIR"/QuorumAndBatchProof.olean \
       "$SCRIPT_DIR"/StreamingVerifierProof.olean "$SCRIPT_DIR"/SignerSpec.olean "$ldir/"
    cp "$SCRIPT_DIR"/BlincsSigner/TypesExternal.lean "$SCRIPT_DIR"/BlincsSigner/FunsExternal.lean "$ldir/BlincsSigner/"
    cp "$SCRIPT_DIR"/BlincsSignerVerify.lean "$ldir/"
    cp "$SCRIPT_DIR"/SignerBridge.lean "$SCRIPT_DIR"/SignerBackendProof.lean \
       "$SCRIPT_DIR"/ServilSignerProof.lean \
       "$SCRIPT_DIR"/SignerCoreProof.lean "$SCRIPT_DIR"/SignerProof.lean \
       "$SCRIPT_DIR"/StreamingSignerProof.lean "$ldir/"
    base_mods=(BlincsSigner/TypesExternal BlincsSigner/Types BlincsSigner/FunsExternal BlincsSigner/Funs BlincsSignerVerify)
  else
    cp "$SCRIPT_DIR"/BlincsSpec.olean "$SCRIPT_DIR"/BlincsSpec.lean "$ldir/"
    cp "$SCRIPT_DIR"/BlincsVerify/TypesExternal.lean "$SCRIPT_DIR"/BlincsVerify/FunsExternal.lean "$ldir/BlincsVerify/"
    cp "$SCRIPT_DIR"/BlincsFlagshipVerify.lean "$ldir/"
    cp "$SCRIPT_DIR"/BackendContract.lean "$SCRIPT_DIR"/ServilVerifyProof.lean \
       "$SCRIPT_DIR"/ShapeAndTweaksProof.lean \
       "$SCRIPT_DIR"/CodingProof.lean "$SCRIPT_DIR"/EndToEndFlagshipProof.lean \
       "$SCRIPT_DIR"/Base32Proof.lean "$SCRIPT_DIR"/QuorumAndBatchProof.lean \
       "$SCRIPT_DIR"/StreamingVerifierProof.lean "$ldir/"
    base_mods=(BlincsVerify/TypesExternal BlincsVerify/Types BlincsVerify/FunsExternal BlincsVerify/Funs BlincsFlagshipVerify)
  fi

  if ! REPO_DIR="$rdir" OUT_DIR="$ldir" "$extract_script" >"$cdir/extract.log" 2>&1; then
    echo "FAIL [$cid] unexpected Charon/Aeneas extraction error ($desc)" >&2
    tail -n 20 "$cdir/extract.log" >&2
    return 1
  fi

  for m in "${base_mods[@]}"; do
    if ! (cd "$ldir" && LEAN_PATH="$AENEAS_LP:$ldir" "$LEAN_BIN" -DwarningAsError=true -R . -o "${m}.olean" "${m}.lean" >"$cdir/lean_${m//\//_}.log" 2>&1); then
      echo "FAIL [$cid] extracted module ${m} itself failed to elaborate ($desc)" >&2
      tail -n 20 "$cdir/lean_${m//\//_}.log" >&2
      return 1
    fi
  done

  IFS=',' read -r -a mods <<< "$chain"
  local target_mod="${mods[${#mods[@]}-1]}"
  local failed_mod=""
  local failed_rc=0
  for m in "${mods[@]}"; do
    local rc=0
    (cd "$ldir" && LEAN_PATH="$AENEAS_LP:$ldir" "$LEAN_BIN" -DwarningAsError=true -R . -o "${m}.olean" "${m}.lean" >"$cdir/lean_${m}.log" 2>&1) || rc=$?
    if [[ "$rc" -ne 0 ]]; then
      failed_mod="$m"
      failed_rc="$rc"
      break
    fi
  done

  if [[ -z "$failed_mod" ]]; then
    echo "FAIL [$cid] Lean ACCEPTED mutated Rust code! ($desc)" >&2
    return 1
  fi
  if [[ "$failed_mod" != "$target_mod" ]]; then
    echo "FAIL [$cid] failed prematurely in ${failed_mod}.lean (rc=${failed_rc}) instead of designated target ${target_mod}.lean ($desc)" >&2
    tail -n 25 "$cdir/lean_${failed_mod}.log" >&2
    return 1
  fi
  if [[ ! -f "$SCRIPT_DIR/${target_mod}.olean" ]]; then
    echo "FAIL [$cid] missing baseline ${target_mod}.olean in $SCRIPT_DIR (run verify_flagship.sh or compile baseline modules first)" >&2
    return 1
  fi
  if [[ "$SCRIPT_DIR/${target_mod}.lean" -nt "$SCRIPT_DIR/${target_mod}.olean" ]]; then
    echo "FAIL [$cid] stale baseline ${target_mod}.olean (older than ${target_mod}.lean)" >&2
    return 1
  fi
  if ! cmp -s "$ldir/${target_mod}.lean" "$SCRIPT_DIR/${target_mod}.lean"; then
    echo "FAIL [$cid] mutated-run ${target_mod}.lean diverged from baseline $SCRIPT_DIR/${target_mod}.lean" >&2
    return 1
  fi
  local diag=""
  if ! diag="$(python3 - "$cid" "$target_mod" "$failed_rc" "$cdir/lean_${failed_mod}.log" "$LEAN_BIN" "$WORK/check_thm_line.lean" "$AENEAS_LP:$SCRIPT_DIR" <<'PY'
import os, re, subprocess, sys
cid, mod, rc, log_path, lean_bin, checker_lean, lean_path = (
    sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6], sys.argv[7]
)
out = open(log_path, encoding="utf-8", errors="replace").read()
if rc != 1:
    print(f"FAIL [{cid}] expected Lean diagnostic exit rc=1 in {mod}.lean, got rc={rc}\n{out[-1200:]}", file=sys.stderr)
    sys.exit(1)
loc_re = re.compile(r"^(.+\.lean):(\d+):(\d+): error(?:\([^)]*\))?: (.*)$")
unloc_re = re.compile(r"(?:^|:)\s*error(?:\([^)]*\))?:", re.I)
invalid = (
    "timeout", "timed out", "maximum number of steps", "maximum recursion depth",
    "deep recursion", "excessive memory consumption", "out of memory", "stack overflow",
    "unknown identifier", "unknown constant", "unknown module prefix",
    "object file", "failed to read file", "no such file",
)
secondary = (
    "This simp argument is unused:",
    "unused termination hints, function is not recursive",
    "`simp` made no progress",
    "declaration uses `sorry`",
)
proof_prefixes = (
    "unsolved goals", "Tactic `", "Type mismatch", "Application type mismatch",
    "Not a definitional equality", "omega could not", "scalar_tac",
    "Could not unify the theorem with the target", "Step failed:",
)
all_hits = []
proof_hits = []
for line in out.splitlines():
    m = loc_re.match(line)
    msg = m.group(4) if m else line
    low = msg.lower()
    if any(w in low for w in invalid):
        print(f"FAIL [{cid}] infrastructure/build error in {mod}.lean: {line}", file=sys.stderr)
        sys.exit(1)
    if not m:
        if unloc_re.search(line):
            print(f"FAIL [{cid}] unlocated error in {mod}.lean: {line}", file=sys.stderr)
            sys.exit(1)
        continue
    if not ("/" + m.group(1)).endswith("/" + mod + ".lean"):
        print(f"FAIL [{cid}] error outside designated target {mod}.lean: {line}", file=sys.stderr)
        sys.exit(1)
    pos_key = f"{int(m.group(2))}:{int(m.group(3))}"
    all_hits.append((pos_key, line))
    if any(msg.startswith(s) for s in secondary):
        continue
    if not any(msg.startswith(p) for p in proof_prefixes):
        print(f"FAIL [{cid}] non-proof error in {mod}.lean: {line}", file=sys.stderr)
        sys.exit(1)
    proof_hits.append((pos_key, line))
if not proof_hits:
    print(f"FAIL [{cid}] no positive proof-rejection diagnostic in {mod}.lean:\n{out[-1200:]}", file=sys.stderr)
    sys.exit(1)
unique_pos = sorted({pos for pos, _ in all_hits})
env = dict(os.environ, LEAN_PATH=lean_path)
r = subprocess.run(
    [lean_bin, "--run", checker_lean, mod, *unique_pos],
    env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
)
if r.returncode != 0:
    print(f"FAIL [{cid}] Lean theorem-range metadata check failed for {mod}:\n{r.stdout[-1200:]}", file=sys.stderr)
    sys.exit(1)
thm_by_pos = {}
for row in r.stdout.splitlines():
    if "=thm:" in row:
        pos_key, thm_name = row.split("=thm:", 1)
        thm_by_pos[pos_key] = thm_name
for pos_key, line in all_hits:
    if pos_key not in thm_by_pos:
        print(f"FAIL [{cid}] diagnostic in {mod}.lean:{pos_key} is outside all Lean-kernel theorem/lemma ranges: {line}", file=sys.stderr)
        sys.exit(1)
first_pos, first_line = proof_hits[0]
print(f"[{thm_by_pos[first_pos]}] {first_line}")
PY
  )"; then
    return 1
  fi
  echo "PASS [$cid] live Charon+Aeneas extracted; Lean REJECTED mutated Rust in ${failed_mod}.lean ($desc) — ${diag}"
  return 0
}

MAX_JOBS="${MAX_JOBS:-4}"
echo "=== Running 30/30 Live Planted Rust Fault Controls (10 Verifier + 10 Signer/Host + 10 servil.rs Adapter, MAX_JOBS=${MAX_JOBS}: Charon -> Aeneas -> Lean 4) ==="
FAIL=0
PIDS=()
NAMES=()
flush_batch() {
  for i in "${!PIDS[@]}"; do
    if ! wait "${PIDS[$i]}"; then
      FAIL=1
    fi
    cat "$WORK/${NAMES[$i]}.result"
  done
  PIDS=()
  NAMES=()
}
for spec in "${CONTROLS[@]}"; do
  cid="${spec%%~*}"
  NAMES+=("$cid")
  run_one_control "$spec" >"$WORK/${cid}.result" 2>&1 &
  PIDS+=($!)
  if [[ "${#PIDS[@]}" -ge "$MAX_JOBS" ]]; then
    flush_batch
  fi
done
if [[ "${#PIDS[@]}" -gt 0 ]]; then
  flush_batch
fi

if [[ "$FAIL" -ne 0 ]]; then
  echo "ERROR: One or more planted Rust fault controls FAILED!" >&2
  exit 1
fi
echo "=== ALL 30/30 LIVE PLANTED RUST FAULT CONTROLS PASSED (30/30 REJECTED)!! ==="
