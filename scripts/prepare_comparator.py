#!/usr/bin/env python3
"""Prepare the registered challenge for local comparator verification.

The original task archive is not included. Reconstruct its declarations
from the development source, and require the comment/whitespace-normalized
SHA-256 fingerprint of the actual registered Challenge.lean.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
NAME = "pc003074_periodicAkltQuotientBasisStabilizes"
EXPECTED = "9bdc352af99b28c1f500d62ad364ad78292b8211fb0819dd159a74825b8f406b"

def normalize(s):
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    return re.sub(r"\s+", "", s)

def main():
    operator = (ROOT / "OperatorCore.lean").read_text(encoding="utf-8")
    defs = operator.split("/-- Hermitian local densities", 1)[0]
    final = (ROOT / "FinalAssembly.lean").read_text(encoding="utf-8")
    header = final.split("theorem " + NAME, 1)[1].split(":= by", 1)[0]
    challenge = defs + "\nend\n\nend PhysicsCommons.PC003074\n\nopen PhysicsCommons.PC003074\n\ntheorem " + NAME + header + ":= by sorry\n"
    digest = hashlib.sha256(normalize(challenge).encode()).hexdigest()
    if digest != EXPECTED:
        raise SystemExit("Registered declaration fingerprint mismatch: " + digest)
    (ROOT / "Challenge.lean").write_text(challenge, encoding="utf-8")
    (ROOT / "comparator.json").write_text(json.dumps({
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": [NAME],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }, indent=2), encoding="utf-8")
    print("Registered declaration fingerprint verified:", digest)

if __name__ == "__main__":
    main()
