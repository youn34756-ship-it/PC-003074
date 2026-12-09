#!/usr/bin/env python3
"""Build a standalone Lean source from the development modules.

This script only concatenates source. Successful execution is not a proof
verification; the resulting file must still be accepted by Lean and by the
registered comparator.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = [
    "OperatorCore", "QuotientCore", "TensorCore", "PairingCore",
    "CoherentCore", "WindowCore", "BondCore", "PhysicalDefectCore",
    "OperatorStability", "RingMPSCore", "LocalScalarCore",
    "GlobalScalarCore", "FinalAssembly",
]

def main():
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "submission" / "Solution.lean"
    parts = ["import Mathlib\n"]
    for name in MODULES:
        src = (ROOT / (name + ".lean")).read_text(encoding="utf-8")
        # All local imports have already been included in dependency order.
        src = re.sub(r"^import [^\n]+\n", "", src, flags=re.M)
        # Keep each module's open namespaces and scoped options local.
        # OperatorCore already closes its noncomputable section.
        if name == "OperatorCore":
            # Elaborate the registered constants before any auxiliary declarations.
            parts.append(src)
        else:
            parts.append("\n/- Development module: " + name + " -/\nsection\n" + src + "\nend\n\nend\n")
    result = "\n".join(parts)
    if len(result.encode("utf-8")) > 2_000_000:
        raise SystemExit("Solution exceeds the registered size limit")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(result, encoding="utf-8")
    print(out)

if __name__ == "__main__":
    main()
