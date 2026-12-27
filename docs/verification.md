# Verification guide

## Run locally

Start at the repository root with Python 3.10 or newer. The complete run also needs `g++` with C++17 support. Linux with CPython 3.12 is the tested environment. Assertions are part of the proof checks. Do not use Python optimization flags.

| Command | What runs |
|---|---|
| `python3 -B verify.py` | All 20 archived checks, extra controls, returned polynomial comparison and three new contour runs |
| `python3 -B verify.py --core` | The ten low-dimensional archive checks and all additional runs, using Python only |
| `python3 -B verify.py --new` | Additional implementation and regression checks only |
| `python3 -B audit/replay.py --python` | The 19 original Python checks, omitting the independent C++ enumeration |
| `python3 -B -m checks.canonical` | Enumerate small matching counts and check the interlacing and finite entropy bounds |
| `python3 -B -m checks.first_return` | Enumerate block paths, check local caps and count length-six returns from all 64 oriented representatives |
| `python3 -B -m checks.circle_margin` | Check the two-disk obstruction, the lift supplement and both directional bounds |
| `python3 -B -m checks.walks` | Print the new return tables and the sum of squared endpoint counts |

The workflow in [verify.yml](../.github/workflows/verify.yml) runs the first command on an Ubuntu runner. All mathematical tests run locally without downloading data. The C++ executable is built in a temporary subdirectory, so the checkout must be writable.

A successful full run reports `Checks passed: 20` followed by `All three additional contour certificates passed.` A Python exception, a failed hash, a log mismatch or an incomplete run warrants investigation. A missing compiler alone can be bypassed with the Python subsets above, which cover fewer claims.

## Check the Lean theorems

With Elan installed, run the same Lean build and axiom audit as [the workflow](../.github/workflows/lean.yml) from a clean checkout.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

[The geometry index](../lean/README.md#infinite-periodic-graphs) lists the six placements of the three graphs. Read [the common statement](../lean/Virial/Periodic.lean) alongside the theorem for each placement. The distance parameters in Lean are squared. The [primitive cell proofs](../lean/Virial/Cells.lean) identify the full group of translations before interpreting the orbit counts. Lean checks the parameter and image disks directly. [FourSigns](../lean/Virial/FourSigns.lean) and [SixSigns](../lean/Virial/SixSigns.lean) give the three graph-level sign and radius results. [Audit.lean](../lean/Audit.lean) prints the types and transitive axioms of `Virial.Crystal.signs_four`, `Virial.Hex.signs_six`, `Virial.Crystal.signs_six` and the exact rectangle count `Virial.Rect.four_count`. It checks every imported theorem and axiom in the Virial namespace against the same three permitted axioms.

[CanonicalThermodynamics](../lean/Virial/CanonicalThermodynamics.lean) adds the counting interpretation to all three graph results. The same audit prints the three canonical theorem types and their axioms, together with the definitions of the count, its per-vertex logarithm and the [equivalence](../lean/README.md#fixed-size-matching-entropy). Check that feasibility is eventual and that the occupied fraction is $2i/v$. The separate [enumeration](../checks/canonical.py) checks 1,100 labelled simple graphs on zero through five vertices. At activities $1/64,1,64$ it tests the finite comparisons by clearing denominators in integer arithmetic.

The [first-return proof guide](../lean/README.md#first-returns-and-turn-weights) describes how the kernel proofs relate to the computational enclosures. The [small controls](../checks/first_return.py) use direct integer simplex coordinates and a separate phase coordinate for the lift. With the first edge fixed, the number of first returns of length six depends on the number of switches between halves as follows. The seam is excluded from the turn count.

| Graph | 0 switches | 1 | 2 | 3 | 4 | 5 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Degree 4 in four dimensions | 2 | 0 | 0 | 12 | 6 | 12 | 32 |
| Degree 4 in six dimensions | 2 | 0 | 0 | 0 | 0 | 3 | 5 |
| Degree 5 in six dimensions | 6 | 0 | 0 | 24 | 12 | 0 | 42 |

The test compares each row across all initial labels, both sides and every relevant phase. Longer nonbacktracking return counts can include nonsimple walks. The tables used in the contour replay are still verified computationally.

### Reference records

The [disk proofs](../lean/README.md#reference-equations-on-parameter-disks) read 2,373 integer records. Each uses 19 decimal digits per field, read **from the right**. The leading field can omit leading zeroes. For dyadic interval $[i/m,(i+1)/m]$ on piece $j$, the low field is $10^{10}j+10^5m+i$. Pieces zero through three follow the boundary order. Piece four is the vertical access path. Next come the parameter center's two components and its radius. The remaining pairs store the real and negative imaginary proposal components for the root, bridge and internal depths in order. The scale is $10^{18}$.

The [generator and checker](../checks/reference.py) are separate from the kernel proof. The ordinary verification commands read the committed records, compare every address and disk to the adaptive cover, recompute residuals by clearing one factor of the proposal, and compare all seven turn and prefix fields. Three negative controls per graph change a root, bridge or last internal value. [Lean](../lean/Virial/SampleSmoke.lean) tests rejection of the same nine changes.

To propose fresh data, use a clean working copy and run

```sh
python3 -B -m checks.reference --write
python3 -B -m checks.images --write
python3 -B -m checks.circle_margin --write
python3 -B verify.py --new
```

This rewrites the generated Lean modules. Inspect the diff before using the Lean build and audit commands above. Floating-point proposals may differ between platforms. A changed partition or changed ceilings require checking the new records and updating the corresponding proofs. Rebuilding the existing Lean files requires no Python execution.

### Ordered image records

[ImageRecords](../lean/Virial/ImageRecords.lean) decodes each natural number as $xQ^2+yQ+r$ with $Q=10^{18}$. These three nonnegative fields give a closed disk centered at $(x+iy)/Q$ with radius $r/Q$. The input list fixes the order. The Lean checker requires exact equality with the computed disk and rejects a missing or surplus row. For a boundary piece it requires the squared distance to the target to exceed $(r+\mathrm{clearance})^2$. [Negative controls](../lean/Virial/ImageProbe.lean) include equality at the rounded modulus limit, exact tangency and changes of one grid unit to each of the three stored fields. An inflated radius can still pass both strict inequalities, but fails the equality check.

[The second evaluator](../checks/images.py) independently groups the local terms, evaluates the Lean coefficient rows and tail with rational arithmetic, and checks both signed center components and the final radius. The original covers use 8,226, 3,574 and 1,552 local cases, respectively. Each zero-trial access bound counts as one case. The script also compares the generated files with the committed modules. This comparison can expose platform-dependent variation in the proposal generator. The Lean build always reads the committed integers.

[The circular comparison](analysis.md#5-directional-comparison-on-the-circles) has a separate lift supplement with 106 image records. The low bit of the mask refers to the first row. A set bit replaces one parent with the next two children in order. The original 711-arc winding computation and its output are unchanged.

For each final arc, [circle_margin.py](../checks/circle_margin.py) checks the midpoint clearance and recomputes the scaled displacement bound used in Lean. The latter test must fail on the original lift list and pass on the refined lift and degree-five lists. [The kernel test](../lean/Virial/DirectionTables.lean) verifies all three outcomes directly. Access rows are outside the directional test. The [access proof](../lean/Virial/ImageAccess.lean) checks those rows separately.

## What the numbers mean

For the rectangle, [the cut test](../lean/Virial/RectangleTable.lean) checks every boundary row against the two real rays. Kernel controls reject contact with a forbidden ray, a disk touching the origin and wrong signs on either side of the two midpoint switches. [The numerical test](../checks/contours.py) computes distances by orthogonal projection and repeats the polygon winding in reverse. The rays and the winding target have different clearances. See [the six-piece calculation](analysis.md#6-rectangle-winding-and-zero-count).

The new checker prints a bound for the largest density modulus over the boundary and access path, and a lower bound for the distance from the boundary image to the target. Divide the printed integers by the displayed scale $10^{18}$. A successful result requires strict inequalities at every accepted piece and a winding number of two.

The following values are rounded outwards from the [reference run](additional-run.txt). Different valid proposals for disk centers may change subdivisions and last digits.

| Degree | Space | Boundary and access pieces | Density modulus at most | Clearance at least |
|---:|---|---:|---:|---:|
| 4 | $\mathbb R^4$ | 1,355 and 16 | 0.993198 | 0.001500 |
| 4 | $\mathbb R^6$ | 711 and 19 | 0.967532 | 0.000104 |
| 5 | $\mathbb R^6$ | 256 and 16 | 0.936347 | 0.002440 |

The additional checker uses the same estimates and target densities as the archived work. It verifies the image of the actual density directly on an adaptive partition. The original circle tests instead compare with a prescribed rotating direction. For the four-dimensional rectangle the archive also contains two separate strict calculations, using 1,805 and 1,988 boundary pieces. See the [comparison log](../audit/dim26_secondopinion/compare.log) and the [second strict log](../audit/dim26_secondopinion/strict.log).

## How to audit the evidence

1. **Geometry.** Start with pp. 2–5 of the [report](Lunars-Dimension-Audit.pdf). Compare the proposed edge rules with the [Lean network](../lean/Virial/Network.lean) and the [phase-dependent jumps](../lean/Virial/HexNetwork.lean). The [triangle lift proof](../audit/dim26_hexref/proof.md) supplies the phase and period calculations.
2. **Return weights.** Compare the grouped bound in the [analytic certificate](../audit/dim26_analytic/certificate.md) with [error.py](../checks/error.py). The exceptional immediate root departure must remain in the estimate. The two turn weights count the internal paths of a whole group before taking a modulus.
3. **Contours.** Review [the enclosure method](analysis.md), including the residual inequality, the tail sum, the access path and the homotopy. The [negative controls](../checks/selftest.py) check rejection of disconnected disks, a disk containing the target and a divergent geometric tail.
4. **Passage to coefficients.** Read pp. 6 and 10 of the report and [the entropy argument](../audit/previous/entropy.md). The [Lean argument](../lean/README.md#fixed-size-matching-entropy) uses the strict pressure minimum, coefficient interlacing and the convergence of pressures along period quotients. Computer arithmetic alone does not establish these steps.
5. **Separate large examples.** Read pp. 11–13 and the [guide to the archived proof notes](../audit/README.md). The larger common dimensions are sufficient bounds. The construction with step 786,432 preserves the specified coefficient orders. The two signed-matrix progressions preserve the larger exact graph balls.

## Evidence and provenance

The [audit directory](../audit/) reproduces the contents of the 26 December 2026 research supplement, including earlier work cited in the notes. The archive driver checks the original [SHA-256 manifest](../audit/SHA256SUMS) and compares standard output against saved logs. Some auxiliary decimal formatting in the older logs may be runtime-dependent. Inspect any difference before accepting it. Run modified scripts separately in a working copy.

The supplied [PDF](Lunars-Dimension-Audit.pdf) and the [source](../audit/Dimensions.tex) have the same 14 rendered pages. To rebuild in a standard TeX Live installation with pdfLaTeX, Latin Modern, TikZ, microtype and hyperref, use

```sh
mkdir -p build
pdflatex -no-shell-escape -halt-on-error -output-directory=build audit/Dimensions.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build audit/Dimensions.tex
```

The PDF records the original audit. The additional implementation was written afterwards. The archived report's reference to a separate supplement corresponds to `audit/` in this repository. A rebuilt PDF can differ in metadata and byte content.

The three results are presented for mathematical scrutiny. The public package makes no priority claim, and the [Lean project](../lean/README.md) records exactly which implications have been formalized. Reproduction of integer inequalities and human review of their interpretation serve different purposes.
