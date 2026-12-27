"""Check the additional Lean module for Proposition 6, or inspect its saved report."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "formal"
FILE = SRC / "DirectControl.lean"
SAVED = ROOT / "results/theory/lean/direct.json"
NAMES = {"Rotation.Align.Direct." + s for s in (
    "prefix_bound", "prefix_exact", "through_twenty", "transitions", "invariant", "no_padding"
)}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def binding():
    core = SAVED.with_name("verification.json")
    checked = {item["file"]: item["sha256"] for item in json.loads(core.read_bytes())["files"]}
    seen = {}

    def visit(path):
        name = path.relative_to(SRC).as_posix()
        if name in seen:
            return
        seen[name] = digest(path)
        if path != FILE:
            assert checked[name] == seen[name]
        text = path.read_text(encoding="utf8")
        for mod in re.findall(r"^import (Rotation\.[\w.]+)", text, re.M):
            visit(SRC / (mod.replace(".", "/") + ".lean"))

    visit(FILE)
    code = FILE.read_text(encoding="utf8")
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern|run_tac|run_cmd)\b", code)
    assert set(re.findall(r"^#print axioms (.+)$", code, re.M)) == NAMES
    assert len(seen) == 25
    return {"lean": "4.24.0", "sources": seen, "checker": digest(Path(__file__))}


def compile_and_read(use_env):
    cmd = ["lean"] if use_env else ["lake", "env", "lean"]
    version = subprocess.check_output(cmd + ["--version"], cwd=SRC, encoding="utf8")
    assert "4.24.0" in version, version
    log = subprocess.check_output(cmd + ["--json", FILE.name], cwd=SRC, encoding="utf8")
    queries = {}
    for line in log.splitlines():
        msg = json.loads(line)
        assert msg["severity"] == "information", msg
        found = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", msg["data"])
        assert found and found[1] not in queries, msg
        queries[found[1]] = sorted(found[2].split(", ")) if found[2] else []
    return queries


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stored", action="store_true", help="inspect source bindings only")
    p.add_argument("--use-env", action="store_true", help="use lean on PATH with a prepared LEAN_PATH")
    p.add_argument("--report", type=Path, help="write a new report at this path")
    args = p.parse_args()
    result = binding()
    if args.stored:
        assert not args.report and not args.use_env
        queries = json.loads(SAVED.read_bytes())["axioms"]
    else:
        queries = compile_and_read(args.use_env)
    assert queries.keys() == NAMES
    for deps in queries.values():
        assert set(deps) <= {"propext", "Classical.choice", "Quot.sound"}
    result["axioms"] = queries
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_bytes((json.dumps(result, sort_keys=True, indent=2) + "\n").encode())
    else:
        assert result == json.loads(SAVED.read_bytes())
    print("DirectControl:", "saved bindings verified" if args.stored else "recompiled",
          "with 24 imported sources and 6 axiom queries")


if __name__ == "__main__":
    main()
