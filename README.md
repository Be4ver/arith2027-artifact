# Lean proofs and integer certificates for two-product matrix multiplication

This repository covers the scalar approximation problem, its transfer to dot products and theorems about grouped rounding. The checks run without an accelerator. The device model is a hypothesis of the rounding theorems. The repository contains no hardware captures.

## Check the certificates

Run the following from the repository root with Python 3.10 or later and assertions enabled. Only the standard library is needed.

~~~sh
python -B scripts/certificates.py
python -B scripts/check_direct.py --stored
~~~

The first command verifies [file hashes](SHA256SUMS), recomputes the upper covers, checks rational polynomial margins, regenerates the BF16 table and search, checks the archived lower box geometry, and counts all 1,048,528 ordered partitions of a length-21 dot with groups of at most 16 terms. Every partition gives 34,608,128 ticks instead of the correctly rounded 34,608,132, in units of 2^-20. The second command checks the source hashes in the stored direct-product proof report.

To **recompute the entire lower search** with rational arithmetic and scan all 8,388,609 binary32 inputs in [1,2] for the fixed encoder, run

~~~sh
python -B scripts/certificates.py --rational --grid
~~~

This can take several minutes. The maximum certified relative error for this particular encoder is 21.0723412 ppm to seven decimal places. The lower search eliminates all 1,953,908 active cells across 4,427 phases.

An alternative integer implementation of the lower search uses C++20 and 64-bit integer arithmetic. Compile with assertions enabled.

~~~sh
c++ -std=c++20 -O2 scripts/sieve.cpp -o sieve
python -B scripts/certificates.py --sieve-exe ./sieve
~~~

| Files | Interpretation |
|---|---|
| [Upper covers](certificates/covers) | For t = 3 through 10 the interval counts are 15, 40, 115, 318, 857, 2399, 6712 and 18838. |
| [Lower search](certificates/lower) | For t = 3 through 7 each row fixes a phase. A positive entry counts probes through the first empty intersection. Zero indicates an initially excluded cell. |
| [BF16 table](analysis/half_source.csv) | The Lean executable and Python generator independently produce all 1,025 rows. |
| [Rational margins](results/certificates/budgets.json) and [fixed encoder](results/certificates/worst.json) | These record exact integer or rational computations. The grid scan compares two encoder implementations on the half-open band and checks the upper endpoint separately. |

## Rebuild and audit the proofs

Use Lean 4.24.0. The [proof guide](formal/README.md) lists the exact Mathlib revision, setup, assumptions, theorem names and trusted dependencies. The first two Lake commands normally need network access on a fresh checkout.

~~~sh
cd formal
lake update
lake exe cache get
lake build Rotation
cd ..
python -B scripts/check_formal.py --jobs 4 --report tmp/recheck
python -B scripts/check_direct.py
~~~

The core checker compiles 138 proof files in an empty object directory, audits 206 axiom queries and compares the BF16 table. The separate direct-product module adds six queries. See the [reference reports](results/theory/lean). The Python and C++ certificate searches are separate from kernel verification.

The author set the research direction and objectives and verified the results. OpenAI Codex generated derivations, Lean proofs, code and documentation and ran checks.
