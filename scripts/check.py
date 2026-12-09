#!/usr/bin/env python3
"""Physics Commons V1 verifier (Lean comparator).  Usage: python3 check.py [submission_dir]

Reads <submission_dir>/Solution.lean. The fixed statements are in files/lean/Challenge.lean.
For every target theorem, Lean's official judge `lake comparator` (Lean v4.35.0, the successor of
leanprover/comparator) checks, inside a bubblewrap sandbox, that
  * Solution.lean compiles against the shared prebuilt Mathlib + PhysLean (read-only),
  * the theorem in Solution has exactly the same statement as in Challenge (elaborated types and all
    definitions they mention are compared declaration by declaration),
  * its proof uses no axiom other than propext, Quot.sound, Classical.choice
    (so sorry / sorryAx, native_decide and user `axiom`s are rejected),
  * the Lean kernel accepts the solution environment (replayed from an export, not trusted from .olean).
All theorems are judged in one comparator call; if that fails for a reason other than a build failure,
each theorem is judged on its own (partial credit). Score = sum of the weights of accepted theorems.

The last line printed is one JSON object:
  {"valid": bool, "level": "A" or null, "milestone": str or null, "score": int or null, "message": str}
Exit code is 0 unless the checker itself crashes. Standard library only.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

LEAN_ENV = "/opt/lean-env"
TOOLCHAIN_BIN = LEAN_ENV + "/elan/toolchains/leanprover--lean4---v4.35.0/bin"
HERE = os.path.dirname(os.path.abspath(__file__))
PROJECT = os.path.join(HERE, "lean")   # Physics Commons V1 package layout: <pkg>/lean/
PROJECT_FILES = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "Challenge.lean"]

# ---- task-specific settings ----
THEOREMS = {'pc003074_periodicAkltQuotientBasisStabilizes': 1}   # name -> weight
MILESTONES = [(len(THEOREMS), "L4"), (1, "L3")]   # every target proved = L4 (resolves the open statement)
PERMITTED_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
MAX_BYTES = 2_000_000
TIMEOUT_FIRST = int(os.environ.get("LEAN_CHECK_TIMEOUT", 1800))   # first comparator call (builds Solution)
TIMEOUT_EACH = 900
# Cheap text pre-screen. The verdict comes from comparator; these only give clearer messages and
# block options that should never appear in a submission.
FORBIDDEN = [
    (r"\bdebug\.skipKernelTC\b", "set_option debug.skipKernelTC"),
    (r"\bLean\.Elab\.Command\b|\belab_rules\b|\bmacro_rules\b|@\[\s*command_elab", "custom elaborators/macros"),
    (r"\bimport\s+Challenge\b", "importing Challenge"),
    (r"@\[\s*(implemented_by|extern)\b", "@[implemented_by]/@[extern]"),
]


def report(valid, score=None, milestone=None, message=""):
    print(json.dumps({"valid": valid, "level": "A" if valid else None, "milestone": milestone,
                      "score": score, "message": message[:4000]}))
    return 0


def run(cmd, cwd, env, timeout):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=timeout)
        return p.returncode, p.stdout.decode(errors="replace"), time.time() - t0
    except subprocess.TimeoutExpired as e:
        return None, (e.stdout or b"").decode(errors="replace"), time.time() - t0


def main():
    sub = sys.argv[1] if len(sys.argv) > 1 else "submission"
    path = os.path.join(sub, "Solution.lean")
    if not os.path.isfile(path):
        return report(False, message=f"missing {path}")
    if os.path.getsize(path) > MAX_BYTES:
        return report(False, message=f"Solution.lean larger than {MAX_BYTES} bytes")
    text = open(path, encoding="utf-8", errors="replace").read()
    code = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    code = re.sub(r"--[^\n]*", " ", code)
    for pat, what in FORBIDDEN:
        if re.search(pat, code):
            return report(False, message=f"forbidden construct in Solution.lean: {what}")
    if not os.path.isdir(TOOLCHAIN_BIN):
        return report(False, message=f"Lean environment not found at {LEAN_ENV}")

    base = os.environ.get("TMPDIR") or None
    work = tempfile.mkdtemp(prefix="leancheck-", dir=base)
    try:
        for f in PROJECT_FILES:
            shutil.copy(os.path.join(PROJECT, f), work)
        shutil.copy(path, os.path.join(work, "Solution.lean"))
        env = {"PATH": f"{TOOLCHAIN_BIN}:{LEAN_ENV}/bin:/usr/bin:/bin", "HOME": work, "TMPDIR": work,
               "ELAN_HOME": LEAN_ENV + "/elan", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}
        passed, failed, timings = [], {}, []

        def comparator(names, timeout, tag):
            cfg = os.path.join(work, f"comparator_{tag}.json")
            with open(cfg, "w") as f:
                json.dump({"challenge_module": "Challenge", "solution_module": "Solution",
                           "theorem_names": names, "permitted_axioms": PERMITTED_AXIOMS}, f)
            rc, out, dt = run(["lake", "comparator", f"--config={cfg}"], work, env, timeout)
            timings.append(f"{tag}:{dt:.0f}s")
            errs = [l for l in out.splitlines() if re.match(r"\s*error", l) and "Child exited" not in l]
            why = "timeout" if rc is None else (" | ".join(errs[:6]) or out.strip()[-800:])
            return rc, out, why

        names = list(THEOREMS)
        # 1) all target theorems in one comparator call (builds Challenge + Solution once)
        rc, out, why = comparator(names, TIMEOUT_FIRST, "all")
        if rc == 0:
            passed = names
        elif rc is None or "build failed" in out or "Some required targets logged failures" in out:
            # Solution (or Challenge) did not compile, or timeout: nothing can be accepted
            failed = {n: why for n in names}
        elif len(names) == 1:
            failed = {names[0]: why}
        else:
            # 2) partial credit: judge each theorem on its own (reuses the build in work/.lake)
            for n in names:
                rc1, _, why1 = comparator([n], TIMEOUT_EACH, n)
                if rc1 == 0:
                    passed.append(n)
                else:
                    failed[n] = why1
    finally:
        shutil.rmtree(work, ignore_errors=True)

    score = sum(THEOREMS[n] for n in passed)
    msg = f"accepted {len(passed)}/{len(THEOREMS)}: {passed}; time {' '.join(timings)}"
    if failed:
        first_fail = next(iter(failed.items()))
        msg += f"; rejected {list(failed)}; first rejection [{first_fail[0]}]: {first_fail[1]}"
    if not passed:
        return report(False, message=msg)
    milestone = next((m for t, m in MILESTONES if score >= t), "L0")
    return report(True, score, milestone, msg)


if __name__ == "__main__":
    sys.exit(main())
