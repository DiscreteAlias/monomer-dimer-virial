# Sign changes of monomer–dimer virial and entropy coefficients on vertex-transitive lattices

Lunars Research · 27 December 2026

This package contains the article source, a vector figure, the standalone integer verification for Sections 6 and 7, a reference transcript and an optional drawing program. The paper proves the reduction to the finite checks. An independent reader can repeat every finite check in the article without downloading the formal development.

## Build the paper

Unpack the archive and run the following commands from the directory containing this file. A current TeX Live installation with pdfLaTeX, Latin Modern, AMS packages, booktabs, graphicx, xcolor, geometry, microtype, fancyhdr and hyperref suffices. The bibliography is included in the source.

```sh
pdflatex -halt-on-error Monomer-Dimer-Signs.tex
pdflatex -halt-on-error Monomer-Dimer-Signs.tex
pdflatex -halt-on-error Monomer-Dimer-Signs.tex
```

The output is `Monomer-Dimer-Signs.pdf`. The supplied `contours.pdf` is already suitable for inclusion. No shell escape, external bibliography database or network access is needed.

## Reproduce the certificates

Use Python 3.10 or later with assertions enabled. No third-party library or data file is required. Run from this directory.

```sh
python3 -B supplement/check.py > replay.txt
diff -u supplement/expected.txt replay.txt
```

Require an exit status of zero for each command. The last line should read `All three certificates passed.` The checker rejects optimized mode. The first line specifies the scale for integer bounds. Walk counts, disk counts, winding numbers and denominators are ordinary integers. The transcript is output for comparison only.

| Paper | Implementation in `supplement/check.py` |
|---|---|
| Graphs and half-walk joins | `counts` computes Table 2, all turn-polynomial coefficients and the collision sums. |
| Trial values and targets | `DATA` uses the order of Table 1 and the numbers in Table 3. |
| Reference solutions | `forward` checks the cleared residual and the negative imaginary parts before applying the enclosure lemma. |
| First-return bound | `turns`, `word_bound`, `local` and `disk` evaluate the prefix, suffix and residual costs. |
| Parameter cover | `curves` and `certify` check the sector, high ray, closed intervals, access segments and all disk bounds. |
| Table 4 | `wind` tests avoidance, overlap and exact signed crossings. The reverse traversal is also checked. |

The keys S3, H and S4 designate the 4-dimensional graph of degree 4, the 6-dimensional lift of degree 4 and the 6-dimensional graph of degree 5 respectively. The article uses a direct winding calculation on all three contours.

## Optional illustration

The figure uses floating-point coordinates only for display. It plays no role in the checks. To regenerate it, install ReportLab and DejaVu Sans, then run `python3 -B supplement/figure.py`. This reruns the integer checker and writes `contours.pdf`. If necessary set `FIG_FONT_DIR` to the directory containing `DejaVuSans.ttf` and `DejaVuSans-Bold.ttf`. PDF bytes can differ with the rendering stack.

## Formal verification

The Lean project is hosted separately at [revision 2980176c329fdbe845f3e695bce0e923608f63b4](https://github.com/DiscreteAlias/monomer-dimer-virial/tree/2980176c329fdbe845f3e695bce0e923608f63b4). The Git commit pins Lean 4.28.0 and the dependency manifest. With Git, Elan and network access for dependency downloads, use the following commands.

```sh
git clone https://github.com/DiscreteAlias/monomer-dimer-virial.git
cd monomer-dimer-virial
git checkout --detach 2980176c329fdbe845f3e695bce0e923608f63b4
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The [canonical theorems](https://github.com/DiscreteAlias/monomer-dimer-virial/blob/2980176c329fdbe845f3e695bce0e923608f63b4/lean/Virial/CanonicalThermodynamics.lean) are `Virial.Crystal.canonical_four`, `Virial.Hex.canonical_six` and `Virial.Crystal.canonical_six`. The recorded [Lean run](https://github.com/DiscreteAlias/monomer-dimer-virial/actions/runs/52077936034) and [verification run](https://github.com/DiscreteAlias/monomer-dimer-virial/actions/runs/52077935978) correspond to this revision. Section 8 explains why the proof assistant and the paper checker use different covers of the lift.

## File integrity

Run `sha256sum -c SHA256SUMS` in the unpacked directory before changing the source or regenerating the figure.
