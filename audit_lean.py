#!/usr/bin/env python3
"""Static scan, zero-warning Lean 4.36.0 build, and nonce-signed axiom audit."""

import os
import pathlib
import re
import secrets
import shutil
import subprocess
import sys


def resolve_lean_cmd() -> list[str]:
    if shutil.which("elan"):
        return ["elan", "run", "leanprover/lean4:v4.36.0", "lean"]
    if shutil.which("lean"):
        return ["lean"]
    raise SystemExit("Neither elan nor lean found on PATH")


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent
    src_path = root / "Erdos1182LowerBound.lean"
    if not src_path.exists():
        raise SystemExit(f"Missing {src_path}")

    src = src_path.read_text(encoding="utf-8")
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
            raise SystemExit(f"Forbidden token detected: {tok}")
    if re.search(r"(?<![A-Za-z0-9_])import(?![A-Za-z0-9_])", clean):
        raise SystemExit("Unexpected external import in Erdos1182LowerBound.lean")

    lean_cmd = resolve_lean_cmd()
    olean_path = root / "Erdos1182LowerBound.olean"
    audit_path = root / "AuditTmp.lean"

    r1 = subprocess.run(
        [*lean_cmd, f"--root={root}", "-o", str(olean_path), str(src_path)],
        cwd=root,
        capture_output=True,
        text=True,
    )
    out = (r1.stdout or "") + (r1.stderr or "")
    if r1.returncode != 0 or out.strip():
        raise SystemExit(
            f"Compile failed or emitted warnings (rc={r1.returncode}):\n{out}"
        )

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
    try:
        env = dict(os.environ)
        env["LEAN_PATH"] = str(root)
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
    finally:
        audit_path.unlink(missing_ok=True)
        olean_path.unlink(missing_ok=True)
        for extra in root.glob("Erdos1182LowerBound.olean.*"):
            extra.unlink(missing_ok=True)
        for extra in root.glob("Erdos1182LowerBound.ilean"):
            extra.unlink(missing_ok=True)
        for extra in root.glob("Erdos1182LowerBound.trace"):
            extra.unlink(missing_ok=True)
        for extra in root.glob("Erdos1182LowerBound.ir*"):
            extra.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
