"""Recompile the local proof sources under 'lake env' in a fresh directory."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
conf = json.loads(Path("comparator.json").read_text())
claims = conf["theorem_names"]
axioms = set(conf["permitted_axioms"])
if axioms != {"propext", "Classical.choice", "Quot.sound"}:
    raise ValueError("Unexpected permitted axioms")
jobs = int(os.environ.get("JOBS", "3"))
if not 1 <= jobs <= 64:
    raise ValueError("Use 1 to 64 workers")
imports = re.compile(r"^(?:(?:public|meta) )*import (\S+)", re.M)
names = {}
deps = {}

def collect(m):
    if m in names:
        return
    path = Path(*m.split(".")).with_suffix(".lean")
    if not path.is_file():
        raise FileNotFoundError(path)
    text = path.read_text(encoding="utf-8")
    if not text.startswith("module\n") or len(text.splitlines()) > 10000:
        raise ValueError(f"Check the header or length of {path}")
    if m != "Challenge" and re.search(
            r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|implemented_by)\b", text):
        raise ValueError(f"Review required in {path}")
    names[m] = path
    deps[m] = set()
    for dep in imports.findall(text):
        if dep.split(".")[0] in ("Mathlib", "Init", "Std", "Lean"):
            continue
        if m == "Challenge" or dep == "Challenge":
            raise ValueError(f"Unwanted dependency {m} -> {dep}")
        collect(dep)
        deps[m].add(dep)

for module in ("Challenge", "Solution", "FullReduction"):
    collect(module)

def compile_module(module):
    p = names[module]
    obj = output / p.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["lean", "-j2", "-s", "131072", "-o", str(obj), str(p)],
                   env=env, check=True)
    return module

def check_file(src):
    return subprocess.check_output(["lean", "-s", "131072", src], env=env, text=True)

Path(".lake").mkdir(exist_ok=True)
with TemporaryDirectory(dir=".lake") as directory:
    output = Path(directory).resolve()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(output) + os.pathsep + env["LEAN_PATH"]
    done, remaining, running = set(), set(names), set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while remaining or running:
            ready = {m for m in remaining if deps[m] <= done}
            running.update(pool.submit(compile_module, m) for m in sorted(ready))
            remaining.difference_update(ready)
            if not running:
                raise ValueError("Circular local imports")
            completed, running = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                done.add(future.result())
                if len(done) % 20 == 0:
                    print(f"Compiled {len(done)} of {len(names)} modules", flush=True)
    print(f"Compiled all {len(done)} local modules.", flush=True)
    evidence = check_file("Check.lean")
    for decl in claims:
        match = re.search("'" + re.escape(decl) + r"' depends on axioms: \[([^\]]*)\]", evidence)
        if not match or set(match[1].split(", ")) != axioms:
            raise ValueError(f"Check the dependencies of {decl}")
    print(evidence, end="")
    print(f"Axioms checked for {len(claims)} Solution declarations.", flush=True)
    print(check_file("Verify.lean"), end="")
    print(check_file("Audit.lean"), end="", flush=True)
    subprocess.run(["bash", "scripts/check_rows.sh"], env=env, check=True)

