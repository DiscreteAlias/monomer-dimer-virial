# Monomer–dimer dimension audit • 26 December 2026

This is a proof review and computational supplement. Start with Lunars-Dimension-Audit.pdf, supplied separately. Its LaTeX source is `Dimensions.tex`. The main new calculations concern periodic point sets in dimensions four and six. The large-radius constructions address a stronger and separate geometric requirement.

## Reproduction

Extract the ZIP with the folder structure intact. Run from the directory containing this README. Use Python 3.10 or newer, standard library only, with assertions enabled. The full run also needs a C++17 compiler named `g++`. The original runs used CPython on Linux.

```sh
python3 -B replay.py
```

The driver checks SHA-256 hashes for all source and reference files, runs 20 tests and compares their standard output with the supplied logs. It compiles one independent C++ checker in a temporary subdirectory. It makes no network requests. The following are subsets.

```sh
python3 -B replay.py --small
python3 -B replay.py --python
```

The first runs the ten low-dimensional checks. The second runs all 19 Python checks. The first number printed in each table or program is defined in the corresponding proof note. Floating-point numbers used to select proposals do not serve as certificates. The displayed auxiliary decimals in some logs may depend on the runtime. A log mismatch is reported even if the exact inequalities have passed. If editing files for experiments, work in a copy and run the individual scripts directly because editing changes the hashes.

The report can be rebuilt in a TeX Live environment with pdfLaTeX and the packages listed in the preamble, including Latin Modern, TikZ, microtype and hyperref. Use two passes in a separate build directory. TeX is unnecessary for the checks.

## Reading order

| Question | Where to look |
|---|---|
| Minimal dimensions with optimal global gap, shear and exact cross-block distance | Report pp. 2–5, `lead/distances.py`, `dim26_hexref/proof.md`, `dim26_hexref/verify_hex.py` |
| Why short cycles still allow the sign proof | Report pp. 6–10, `lead/proof.md`, `lead/returns.py`, `lead/winding.py` |
| Sharper four-dimensional estimate | `dim26_analytic/certificate.md`, `dim26_analytic/verify4.py` |
| Independent calculation, stricter settings and polynomial comparison | `dim26_secondopinion/report.md`, `independent.py --strict`, `compare.py` in that folder |
| Previous square-root-three placement and the parallel-edge obstruction | Report p. 11, `dim26_sqrt/independent.md` and `audit.md` |
| Original common dimensions, improved quotients and first-negative orders | Report p. 12, `dim26_base/sharp.md`, `dim26_congreview/review.md` and `independent.cpp` |
| Smaller simultaneous progressions for exact induced balls | Report p. 13, `dim26_low/congruence.md`, then `dim26_low/signed.md`, then `dim26_signedaudit/review.md` |
| Definition of the entropy correction, older witnesses and proof comparison | `previous/entropy.md`, `previous/verify.py`, `previous/verify_blocks.py`, `previous/Contacts.tex` |

## Interpreting the evidence

- Degree four in dimension four uses two separate enclosures of the same contour. The original baseline of 0.995 is tightened to 0.9932 with winding two and margin above 0.0015 in both strict checks. The original log formatting was corrected to show all 15 decimal places in one access bound. The stricter tests run via the second-opinion directory.
- Degree four in dimension six and degree five in dimension six use different circles with the same integer enclosure implementation. The six-dimensional degree-four construction has a third complex coordinate. Its exact interblock gap uses the tilt parameter 16/129. The other tilt 8/33 is a separate comparison. The label **min** in the code denotes the minimum-dimensional example for that block size.
- The low-dimensional graphs prove infinite sign oscillation. No first-negative orders for those graphs are implied by the older block calculation. The progression with step 786432 preserves the earlier first-negative orders. The much larger progressions preserve the indicated exact graph balls. The common dimension refers to two individual point sets.
- The new signed-matrix placement uses the corrected ratio $N/\tau$ for reconstructing the color totals. The independent review records the reason. Some earlier-stage notes discuss weaker choices, or an uncorrected draft for comparison. Use the corrected `dim26_low/signed.md`. The original simple-graph placement does not require this correction.
- The `previous` folder contains selected historical evidence and scripts. References in historical notes to other files in earlier packages are for provenance and are unnecessary for the current replay. The source of the earlier geometric report is included to fix the statements being checked. It is not the new report.
- A clean replay checks finite arithmetic, enumerations and interval certificates. Infinite-graph, symmetry, analytic continuation and optimization arguments are supplied as mathematical proofs. The checks are not a formal verification of those arguments. No public release or priority claim is made.

