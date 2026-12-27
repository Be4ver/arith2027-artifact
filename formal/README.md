# Lean verification guide

The entry point [Rotation.lean](Rotation.lean) imports all proof modules in [Rotation](Rotation). The stand-alone [EmitTable.lean](EmitTable.lean) executable prints the BF16 table after compilation. The public theorem names below omit `Rotation.`.

## Clean build

Use Lean 4.24.0 and the Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` specified in [lakefile.toml](lakefile.toml). From this directory, with Git and the matching toolchain, the following commands prepare external dependencies and build with Lake. The first two need network access on a new machine.

```sh
lake update
lake exe cache get
lake build Rotation
```

For a clean audit from the package root, leave assertions enabled in Python 3.10+ and run

```sh
python -B scripts/check_formal.py --jobs 4 --report tmp/recheck
```

For an existing checkout with the dependency cache already built, add `--mathlib /path/to/mathlib4`. The checker uses Lean on PATH and never downloads packages. It checks the exact Git heads of Mathlib and its dependencies and requires a clean tracked tree. It creates an empty object directory and compiles the entire local import graph. It rejects warnings, errors, omitted modules, forbidden proof shortcuts and unrecognized axiom reports. It checks the table executable against [all 1,025 rows](../analysis/half_source.csv) with LF newlines.

The [reference report](../results/theory/lean/verification.json) binds the tool, settings, source files, table executable and CSV by SHA-256. It covers **138 proof files** and **206 explicit axiom queries**. Only `propext`, `Classical.choice` and `Quot.sound` are admitted as dependencies of the audited statements. Some proofs require fewer. A new path or operating system can change version strings or line endings. Compare the parsed report and named statements in those environments. The Lean kernel, compiler used for the table, Mathlib and its local cache form part of the trusted environment.

## Read these statements first

| Mathematical claim | Files and entries | Scope |
|---|---|---|
| Theorem 1, Lemma 2 | [ChaseBound](Rotation/ChaseBound.lean) · `Chase.obstruction`, `seven_eighths`, `two_thirds` | Four independent maps and two real weights. One side of the determinant inequality works for all pairs. |
| Finite upper bound 2 | [TwoUpper](Rotation/TwoUpper.lean) · `Two.encode`, `common_upper`, `minimax` | At least 11 significant bits. Common maps and positive coefficients. |
| Fixed limiting scores | [ReferenceScore](Rotation/ReferenceScore.lean) · `Two.Reference.reference_upper` | The 1.25 phase and limiting coefficients give the explicit bound $(1.922+13r)T$. |
| Improved upper bound | [TightUpper](Rotation/TightUpper.lean) · `Two.tighter`, `finite_190`, `at_23`, `limsup_190` | The 1.164 phase gives $1.9T$ for $t\ge24$. `interval_limsup` also records the weaker 1.922 consequence. |
| Finite lower bound and limits | [Moving](Rotation/Moving.lean) · `Chase.moving_ok` and [Continuum](Rotation/Continuum.lean) · `Two.moving_lower`, `interval_lower`, `continuum` | The moving row uses fill radius $rT/128$. It applies to the full interval from $t=16$. The liminf and limsup are over integer precisions. |
| Section 3.2 | [HalfSource](Rotation/HalfSource.lean) · `HalfSource.primary`, `select`, `upper` | Ties to even before the upper-range repair. The theorem proves the constructive upper bound. |
| Theorem 3 | [SignedOpt](Rotation/SignedOpt.lean), [ShortSlots](Rotation/ShortSlots.lean), [ShortTest](Rotation/ShortTest.lean), [ShortGrid](Rotation/ShortGrid.lean) | `Gemm.positive_equiv`, `positive_values`, `signed_fixed`, `signed_sharp`, `short_fixed`, `ppm11`, `ppm16`. Exact summation. |
| Equation (15) | [EightCount](Rotation/EightCount.lean), [EightCharge](Rotation/EightCharge.lean), [EightGrid](Rotation/EightGrid.lean) | `Gemm.Eight.reserve` and `tune`, `Gemm.signedBound.oriented_eight`, `Gemm.eight_fixed`, `Gemm.saturation8`. The last statement applies to any positive output dimensions, $G=2^{19}$ and every $k\ge8$ on the full binary32 band. |
| One final rounding | [FiniteRound](Rotation/FiniteRound.lean), [FiniteDot](Rotation/FiniteDot.lean), [SeventeenPPM](Rotation/SeventeenPPM.lean) | `Finite.project`, `nine_ppm`, `ten_ppm`, `seventeen_ppm`. Any nearest finite result is allowed, including either tie. The hypotheses do not assume that an intermediate weighted sum stays normal. |
| Theorem 4 and (16) | [TickTest](Rotation/TickTest.lean) · `Ticks.seven_tests` and [SevenSteps](Rotation/SevenSteps.lean) · `Shell.Seven.seven_steps` | The first bound uses exact decoding at seven anchors. The second uses binary16 channel values and nearest binary32 outputs. Kernel reduction excludes the integer shell candidates. |
| Section 5.2 | [CommonWeight](Rotation/CommonWeight.lean), [ExactSubset](Rotation/ExactSubset.lean) | `CommonWeight.preserves`, `common_bound` and `Dual.exact_subset` treat unequal weights or different maps. |
| Equation (18) | [Align](Rotation/Align.lean), [Guard](Rotation/Guard.lean), [Feedback](Rotation/Feedback.lean) | `Align.Feedback.bound` maps a clamped leading-exponent definition to `Envelope`. `half` and `single` prove equivalence to base beyond the respective carry thresholds. `single` assumes that each of at most four split products obeys the stated leading-part and remainder bounds. |
| Table 4 | [Probe](Rotation/Probe.lean) · `Align.Probe.midpoint`, `separates` | Integer arithmetic after scaling by the elementary quantum. Checks four carry counts, five thresholds, two parities and three incoming pulses by kernel reduction. It does not authenticate a measured word. |
| Section 6.3, upper bound | [GroupLoss](Rotation/GroupLoss.lean), [Trace](Rotation/Trace.lean), [Separate](Rotation/Separate.lean) | `Align.Envelope.good`, `group_error`, `accumulate`, `separate`. The last combines two independently rounded traces with exact real weights under a mass bound and an ideal error bound. The matrix norm step is entrywise in the manuscript. |
| Section 6.3, lower bound | [Copies](Rotation/Copies.lean), [Bridge](Rotation/Bridge.lean) | `Align.Feedback.repeated`, `block32`, `exact_multiple`, `four_groups`, `uniform_failure`. For each scheme a common pair works at all four lengths and for all permitted exponents. The finite binary16 representation in the proof includes subnormals. The hardware study uses only normals and zeros. |
| Theorem 5 and traces | [Panels](Rotation/Panels.lean), [Guard](Rotation/Guard.lean), [Boundary](Rotation/Boundary.lean) | `Align.guarded_low_first` deduces the two exponent limits from the group envelopes. `Align.Boundary.sixteen` and `seventeen` check the aligned traces on the integer lattice with even ties. |
| Theorem 5, other placements | [PanelPacking](Rotation/PanelPacking.lean) | `Align.Packing.parity` proves the coarser grid. `compact` and `right_justified` handle the two other layouts subject to exponent bounds. `nine` and `twenty` check the first failing traces. |

## Additional module for Proposition 6

[DirectControl.lean](DirectControl.lean) is a separate entry point after `lake build Rotation`. From the artifact root, run `python -B scripts/check_direct.py`. It invokes `lake env lean` in this directory and compares the six axiom queries with [direct.json](../results/theory/lean/direct.json). To use a prepared LEAN_PATH with the project objects, use `--use-env`. To verify only the archived report and its source hashes without Lean, use `--stored`.

The namespace `Rotation.Align.Direct` contains `prefix_exact` and `through_twenty` for a direct prefix of up to four terms followed by up to sixteen. The paper supplies the group decomposition and bounds the exponents. The ordered counterexample uses `Packing.near` in units of $2^{-20}$. The predicate `Reachable` tracks nonempty consecutive groups of lengths 1 to 16, with zero slots omitted. The lemma `transitions` checks the prefix step by kernel reduction. The theorem `no_padding` proves the same incorrect integer for every such path. Relating the explicit integer rule on these small sums to binary32 is an arithmetic argument in the text.

## Conventions and limits

* [Binary](Rotation/Binary.lean) defines a word by a signed magnitude and an unrestricted integral exponent, plus zero. The precision parameter `p` used in `Two.unit` is $t-1$. Thus $m=2^p$, $u=1/(2m)$ and $T=u\sqrt{u}$. [Basic](Rotation/Basic.lean) defines `Samples X e` with radius $e/4$ and includes the point 1. In `Gemm`, `optimum` is the infimum of admissible scalar upper bounds.
* The counting argument uses [ChaseChecks](Rotation/ChaseChecks.lean) and [ChaseFold](Rotation/ChaseFold.lean). `Chase.Track.scales`, `test` and `reject` separate the scale and binade tests. `Chase.binary_floor` and `bfloat_floor` specialize the bounds to the binary32 source. A real existential construction can use either nearest tie when only distance is needed. The released fixed encoder chooses even ties.
* In `Feedback.feedback`, `none` denotes the base rule and `some g` an integer carry count. A log at zero is clamped to the current elementary exponent because a smaller value cannot affect the maximum. All-zero groups can be removed. A nonempty group with a zero fresh sum takes the bypass branch. Rounding assumptions are explicit in `Good` and `Closest`.
* For the two-panel split the sign of the second factor is absorbed in the first. The tick in `Boundary` is $2^{-21}$, giving twice the integers displayed in the paper in units of $2^{-20}$. `low_first` allows exponents up to 29. The envelope proves that 6 suffices here. Exact ties in the universal low-first guarantee allow either fixed nearest rule. The counterexamples use ties to even. In `PanelPacking`, sums are first handled in the same small ticks. Evenness makes each product a multiple of $2^{-20}$. The two positive trace calculations use that latter unit directly. The right-justified lemma assumes two splittings of the same list, at most 16 initial residuals, at most three remaining residuals, at most three early primary products and at most 16 final primary products. The paper instantiates them by the physical positions and proves the exponent bound from the mass. Pad zeros disappear in the list sums. The concrete witnesses check integer equalities and rounding in their stated ranges. The conversion from those integers to a physical output is checked separately.
* Earlier and intermediate results remain as regression checks. For example, `saturation33` and `saturation11` give larger sufficient lengths. Neither one establishes a minimal length. `Shell.Nine.one_diagonal` concerns a separate premise. Only the results mapped above are needed for the present claims.
* The finite searches for the small-precision upper and lower bounds, the discrete BF16 lower bound, the exhaustive maximum of the fixed encoder, and the decoding of captures are checked separately by the full artifact. The one- and three-product comparisons in the introduction to the scalar analysis are elementary arguments on paper. The audit does not establish the hardware implementation of any rule or verify the experiment software.
