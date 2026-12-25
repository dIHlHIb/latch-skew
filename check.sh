#!/bin/sh
# Recheck from sources alone with the installed Lean and its standard library.
set -eu
cd "$(dirname "$0")"
exec python3 -B - <<'PY'
import os, re, shutil, subprocess, tempfile
from pathlib import Path

lean = shutil.which(os.environ.get("LEAN","lean"))
if not lean:
    raise SystemExit("Set LEAN to the executable for Lean 4.19.0.")
lean = os.path.abspath(lean)
env = dict(os.environ, LEAN_PATH=".", LEAN_NUM_THREADS="1")
version = subprocess.check_output([lean,"--version"],text=True,env=env)
if "version 4.19.0," not in version:
    raise SystemExit("Expected Lean 4.19.0")
print(version.strip(),flush=True)
expected = Path("AXIOMS.txt").read_text().splitlines()
forbidden = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|opaque|partial|"
                       r"notation|infix[lr]?|prefix|postfix|syntax|macro|macro_rules|elab|"
                       r"elab_rules|run_cmd|run_tac|ofReduceBool)\b")
report = []
with tempfile.TemporaryDirectory() as work:
    for file in sorted(Path("lean").glob("*.lean")):
        source = file.read_text()
        match = forbidden.search(source)
        if match:
            raise SystemExit(f"{file} contains {match[0]}")
        shutil.copyfile(file, Path(work)/file.name)
        print("Checking", file, flush=True)
        result = subprocess.run([lean,"-j1","-DwarningAsError=true",file.name],
                                cwd=work,env=env,stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,text=True)
        print(result.stdout,end="",flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        report.extend(line for line in result.stdout.splitlines() if "axioms" in line)
if not report or report != expected:
    raise SystemExit("Unexpected axiom report")
print("Lean checks passed.")
PY

