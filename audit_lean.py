#!/usr/bin/env python3
"""Static scan, zero-warning Lean 4.36.0 build, and nonce-signed axiom audit."""

import os
import pathlib
import re
import secrets
import shutil
import subprocess
import sys
import tempfile


def resolve_lean_cmd() -> list[str]:
    if shutil.which("elan"):
        return ["elan", "run", "leanprover/lean4:v4.36.0", "lean"]
    if shutil.which("lean"):
        return ["lean"]
    raise SystemExit("Neither elan nor lean found on PATH")


# Compile order (each file may only import the earlier ones).
MODULES = [
    "Erdos1182LowerBound/Part1.lean",
    "Erdos1182LowerBound/Part2.lean",
    "Erdos1182LowerBound.lean",
]
MAX_LINES = 10_000
INTERNAL_IMPORT = re.compile(
    r"^public import Erdos1182LowerBound\.Part[12][ \t]*$", re.MULTILINE
)


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent
    srcs = []
    for rel in MODULES:
        src_path = root / rel
        if not src_path.exists():
            raise SystemExit(f"Missing {src_path}")
        srcs.append((rel, src_path, src_path.read_text(encoding="utf-8")))
    for rel, _, text in srcs:
        n_lines = len(text.splitlines())
        if n_lines > MAX_LINES:
            raise SystemExit(f"{rel} has {n_lines} lines (max {MAX_LINES})")
    for rel, _, text in srcs:
        _scan(rel, INTERNAL_IMPORT.sub(" ", text))
    _build_and_audit(root, srcs)


def _scan(rel: str, src: str) -> None:
    clean = re.sub(r"/-[\s\S]*?-/", " ", re.sub(r"--.*", " ", src))
    forbidden = [
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "implemented_by",
        "extern",
        "debug.skipKernelTC",
        "#exit",
        "prelude",
        "native_decide",
        "partial",
    ]
    for tok in forbidden:
        if re.search(rf"(?<![A-Za-z0-9_]){re.escape(tok)}(?![A-Za-z0-9_])", clean):
            raise SystemExit(f"Forbidden token detected in {rel}: {tok}")
    if re.search(r"(?<![A-Za-z0-9_])import(?![A-Za-z0-9_])", clean):
        raise SystemExit(f"Unexpected external import in {rel}")


def _build_and_audit(root: pathlib.Path, srcs) -> None:
    lean_cmd = resolve_lean_cmd()
    build = pathlib.Path(tempfile.mkdtemp(prefix="lean_audit_"))
    audit_path = build / "AuditTmp.lean"
    env = dict(os.environ)
    env["LEAN_PATH"] = str(build)

    try:
        for rel, src_path, _ in srcs:
            olean = build / pathlib.Path(rel).with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            r1 = subprocess.run(
                [*lean_cmd, f"--root={root}", "-o", str(olean), str(src_path)],
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
            )
            out = (r1.stdout or "") + (r1.stderr or "")
            if r1.returncode != 0 or out.strip():
                raise SystemExit(
                    f"Compile of {rel} failed or emitted warnings (rc={r1.returncode}):\n{out}"
                )
        _audit(root, lean_cmd, env, audit_path)
    finally:
        shutil.rmtree(build, ignore_errors=True)


def _audit(root, lean_cmd, env, audit_path) -> None:

    nonce = secrets.token_hex(16)
    required_theorems = [
        "Erdos1182LowerBound.erdos_1182_three_good",
        "Erdos1182LowerBound.erdos_1182_lower_bound",
        "Erdos1182LowerBound.erdos_1182_beats_v4_at_22",
        "Erdos1182LowerBound.erdos_1182_beats_v4_record",
        "Erdos1182LowerBound.erdos_1182_beats_v3_record",
        "Erdos1182LowerBound.erdos_1182_beats_v2_record",
        "Erdos1182LowerBound.erdos_1182_beats_seven_sixths",
        "Erdos1182LowerBound.simple_three_good_of_43e_le",
        "Erdos1182LowerBound.core_embeds_of_43k_le_4p",
        "Erdos1182LowerBound.bipartite_matching_of_mindeg_edge_bound",
        "Erdos1182LowerBound.ramsey_K3_le_v_add_two_e",
        "Erdos1182LowerBound.hall_marriage",
    ]
    req_lean = "[" + ", ".join(f"`{t}" for t in required_theorems) + "]"
    audit = f"""import Lean
import Erdos1182LowerBound
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name := {req_lean}
  for r in required do
    if !(env.contains r) then
      throwError "Missing required theorem: {{r}}"
  let mut cnt := 0
  let mut bad := #[]
  for (n, _) in env.constants.toList do
    let s := n.toString
    if s.startsWith "Erdos1182LowerBound." && !s.contains "._" then
      cnt := cnt + 1
      let axs ← Lean.collectAxioms n
      for a in axs do
        if !allowed.contains a then
          bad := bad.push (s, a.toString)
  if bad.size > 0 then
    throwError "Disallowed axioms: {{bad}}"
  IO.println s!"AXIOM_AUDIT_OK {nonce} decls={{cnt}}"
"""
    audit_path.write_text(audit, encoding="utf-8")
    if True:
        r2 = subprocess.run(
            [*lean_cmd, str(audit_path)],
            cwd=root,
            env=env,
            capture_output=True,
            text=True,
        )
        print(f"audit_rc={r2.returncode}")
        if r2.stdout.strip():
            print(r2.stdout.strip())
        if r2.stderr.strip():
            print(r2.stderr.strip(), file=sys.stderr)
        if r2.returncode != 0 or f"AXIOM_AUDIT_OK {nonce}" not in r2.stdout:
            raise SystemExit(f"Axiom audit failed (rc={r2.returncode})")


if __name__ == "__main__":
    main()
