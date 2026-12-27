"""Device-free checks for the finite searches and ordered direct products."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def witness():
    """Count all ways to partition the 21 terms into ordered groups of 1..16."""
    import struct

    def rounded(ticks):
        # All exact tick counts fit in binary64 before the conversion to binary32.
        word = struct.pack(">f", ticks / 2**20)
        value = struct.unpack(">f", word)[0] * 2**20
        assert value.is_integer()
        return int(value)

    terms = [2048**2]*4 + [1025**2] + [1024**2]*15 + [1025*1026]
    states = [Counter({0: 1})]
    for j in range(1, 22):
        after = Counter()
        for i in range(max(0, j-16), j):
            block = sum(terms[i:j])
            for before, count in states[i].items():
                after[rounded(before + block)] += count
        assert len(after) == 1
        states.append(after)
    actual, ways = states[21].most_common()[0]
    expected = rounded(sum(terms))
    assert actual == 34608128 and expected == 34608132
    print(f"Proposition 6: all {ways:,} ordered partitions give {actual}, "
          f"one rounding gives {expected} (units of 2^-20)", flush=True)


def run(name, *args):
    subprocess.run([sys.executable, "-B", "-X", "utf8", ROOT/"scripts"/(name + ".py"),
                    *map(str, args)], cwd=ROOT, check=True)


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise RuntimeError("Use Python >= 3.10 with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rational", action="store_true", help="recompute the full rational sieve")
    p.add_argument("--sieve-exe", type=Path, help="path to the compiled C++20 integer sieve")
    p.add_argument("--grid", action="store_true", help="scan the full binary32 band")
    args = p.parse_args()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="ascii").splitlines():
        tag, name = line.split("  ", 1)
        path = (ROOT/name).resolve()
        assert path.is_relative_to(ROOT) and sha256(path.read_bytes()).hexdigest() == tag, name
    witness()
    with tempfile.TemporaryDirectory(prefix="arith-certificate-") as scratch:
        work = Path(scratch)
        run("cover", work)
        run("budgets", work/"results/certificates")
        run("half_source", work/"analysis")
        run("check_boxes")
        if args.sieve_exe:
            run("check_boxes", "--exe", args.sieve_exe.resolve(), "--out", work)
        if args.rational:
            run("short_formats")
        if args.grid:
            run("grid_audit", work/"results/certificates")
        files = [f for f in work.rglob("*") if f.is_file()]
        for f in files:
            assert f.read_bytes() == (ROOT/f.relative_to(work)).read_bytes(), f.name
        print("PASS. Byte-identical regenerated files", len(files))
    print("Lower search recomputed:", bool(args.sieve_exe or args.rational),
          "closed-grid scan:", args.grid)


if __name__ == "__main__":
    main()
