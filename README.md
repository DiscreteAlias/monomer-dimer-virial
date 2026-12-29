# Monomer–dimer signs, random graphs and spectral recovery

**Lunars Research**

[Periodic graphs](#the-three-results) · [Random bipartite graphs](#finite-random-bipartite-graphs) · [Inverse problem](#recovering-a-base-spectrum-from-one-matching-count)

[Manuscript (PDF, 16 pages)](paper/Monomer-Dimer-Signs.pdf) · [Source package](paper/Monomer-Dimer-Signs-source.zip) · [LaTeX](paper/Monomer-Dimer-Signs.tex) · [Standalone checker](paper/supplement/check.py) · [Build instructions](paper/README.md)

[Three graph theorems](lean/Virial/CanonicalThermodynamics.lean) · [Lean proof guide](lean/README.md) · [Computational verification](docs/verification.md) · [Original 14-page audit](docs/Lunars-Dimension-Audit.pdf)

We construct three connected infinite periodic bipartite graphs on which the monomer–dimer virial coefficients and the analytic entropy corrections **each take both signs infinitely often**. Every graph is regular and vertex-transitive. Its edges are exactly the pairs of sites at the minimum distance.

These graphs disprove I.4 and II.3 of [Federbush, *Four Amazing Positivities with Dimers/i-Matchings*](https://arxiv.org/abs/2105.10772v5) under his [periodic-graph definition of a lattice](https://arxiv.org/abs/1712.00613v4). Positivity on the usual hypercubic grids remains a separate question.

## The three results

For each graph the virial and entropy-correction series have a common radius $R$. Each sign part of each sequence has root limsup $1/R>1$. The last column gives strict upper bounds on the radius.

| Lean theorem in `Virial` | Degree | Dimension | Block | Sites per primitive cell | Minimum nonedge distance | Radius |
|---|---:|---:|---|---:|---|---:|
| [`Crystal.canonical_four`](lean/Virial/CanonicalThermodynamics.lean#L65) | 4 | 4 | $K_{3,3}$ | 12 | $\sqrt{3/2}$ | $<0.9932$ |
| [`Hex.canonical_six`](lean/Virial/CanonicalThermodynamics.lean#L38) | 4 | 6 | $K_{3,3}$ | 36 | $\sqrt{3/2}$ | $<0.9700$ |
| [`Crystal.canonical_six`](lean/Virial/CanonicalThermodynamics.lean#L51) | 5 | 6 | $K_{4,4}$ | 16 | $\sqrt{4/3}$ | $<0.9400$ |

**A consequence at physical density.** On the degree-five graph at covered fraction $p=0.95$, the individual terms of both series have subsequences tending to positive and negative infinity. Indeed $p/R>1$. The pressure and entropy themselves are real analytic at that density.

**Thermodynamic limit.** Let $\Lambda$ be the translation lattice of a placement. Lean proves the [fixed-size matching interpretation](lean/Virial/CanonicalVolumes.lean) on quotients by $j\Lambda$ with $j\ge 6$ and $j\to\infty$. For every sequence of sizes $i$ with $2i/v\to p\in[0,1)$, where $v$ is the number of sites, the matching counts are eventually positive and their logarithms per site converge to $S(p)$. Volume growth alone can leave a short period fixed.

**Geometry.** Each graph has two [primitive Euclidean placements](lean/README.md#infinite-periodic-graphs). The [radial simplex placements](lean/Virial/Crystals.lean) have closest interblock nonedge distance $\sqrt{2+\sqrt{2}}$. The [untilted lift](lean/Virial/Twisted.lean) has distance $\sqrt{5/2}$. The [sheared simplices](lean/Virial/Sheared.lean) and [tilted lift](lean/Virial/Tilted.lean) attain $\sqrt{3}$. The dimension lower bounds four and six require the specified induced blocks at their optimal global nonedge gap.

## Finite random bipartite graphs

[Emma Vine](https://doi.org/10.5281/zenodo.25579974) previously proved the simultaneous graph and virial positivity inequalities for fixed degree at least three, including a stronger factorial correction. Her [Lean proof](https://github.com/emmavine/asymptotic-combinatorics/tree/8610a22750e626fe540f43208404cb6873ce92a4/matching-positivity/lean) covers the labelled bipartite case. Her article also gives a weighted Poisson limit.

Our [finite-graph development](lean/README.md#finite-random-bipartite-graphs) proves simultaneous relative-error bounds for two prescribed labelled parts. It also [compares the logarithmic Newton coefficients](lean/Virial/RandomLogCoupling.lean) with the cycles observed in the same graph through orders proportional to $\log n$. The [coupling theorem](lean/Virial/RandomCommonCoupling.lean) realizes the graphs for all sufficiently large sizes together with one sequence of independent Poisson counts. Lean [compares both full maxima](lean/Virial/RandomCommonMaxima.lean) on this probability space and proves that $n$ times the virial maximum [converges in distribution](lean/Virial/RandomStreamLimit.lean) to an [atomic law with unbounded support](lean/Virial/RandomVirialLaw.lean).

## Recovering a base spectrum from one matching count

Fix a known degree $d \ge 3$. Start with any fixed finite connected simple $d$-regular bipartite base and independently choose a uniform bijection of the two fibres over each base edge. In the resulting lift, let $n$ be the number of vertices per side and $M_k$ the number of matchings of size $k$.

[**One estimator for each degree**](lean/Virial/RandomLiftCatalogue.lean) recovers the base adjacency characteristic polynomial from $n,k,M_k$ with probability tending to one whenever $k \to \infty$ and $k/n \to 0$ along admissible sizes. This recovers all eigenvalue multiplicities. Cospectral bases share the same target.

The guarantee is pointwise in the fixed base. It assumes the count is supplied and makes no runtime claim. See the [proof guide](lean/README.md#one-count-spectral-recovery) for the sampling law, precision bounds and the precise hypotheses of the separate testing criterion.

### Testing two bases after deletion

Fix two such bases with different adjacency characteristic polynomials and a common retention parameter $0 \le a \le 1$. Delete $\lfloor(1-a)dn\rfloor$ uniformly chosen edges, rematch the exposed stubs uniformly across the bipartition, then condition on simplicity.

[**The testing threshold**](lean/Virial/RandomNoiseTest.lean) compares the nonbacktracking spectra. For some $c>0$, whenever $k\to\infty$ and $k\le c\log n$ on common admissible sizes, one exact $M_k$ distinguishes the two bases with vanishing error **if and only if** some squared nonbacktracking eigenvalue $z$ has different multiplicities and $a\sqrt{|z|}\ge\sqrt{d-1}$. Equality suffices. A large eigenvalue shared with equal multiplicity cannot witness the threshold.

[**Exact optimal error**](lean/Virial/RandomNoiseOptimal.lean) in this logarithmic range is expressed using the overlaps of the two Poisson laws for even cycles. The minimum sum of the two error probabilities tends to the infimum of those overlaps over finite prefixes. This also covers cospectral bases. [Below threshold](lean/Virial/RandomNoiseRegimes.lean), different characteristic polynomials and positive retention give a limit strictly between zero and one.

[**Recovery for every growing sublinear order**](lean/Virial/RandomNoiseSublinear.lean) holds under the same spectral inequality, including equality. A specific rule attains the Poisson limit whenever $k\to\infty$ and $k/n\to0$. Beyond the logarithmic range, optimality of that rule below threshold remains open.

The [proof guide](lean/README.md#the-noisy-two-base-test) gives the sampling model, error formula, truncation bound and the different roles of the two order ranges.

## Reproduce

### Manuscript and standalone certificates

With Python 3.10+ and assertions enabled, run from the repository root

```sh
python3 -B paper/supplement/check.py > replay.txt
diff -u paper/supplement/expected.txt replay.txt
```

Both commands should exit successfully. The checker uses only the Python standard library. It verifies all three windings with integer bounds in units of $10^{-24}$. For the lift it uses 713 boundary disks. Lean uses 764 refined arcs for a stronger directional comparison. Section 8 of the [paper](paper/Monomer-Dimer-Signs.pdf) explains the two calculations.

The [source package](paper/Monomer-Dimer-Signs-source.zip) includes the figure, checker and reference transcript. [Paper CI](.github/workflows/paper.yml) compares the unpacked files with the archive, replays the transcript and compiles the manuscript. The [proof revision cited in the paper](https://github.com/DiscreteAlias/monomer-dimer-virial/tree/2980176c329fdbe845f3e695bce0e923608f63b4) remains available.

### Formal proof

With Elan installed, run from the repository root

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The [toolchain](lean/lean-toolchain) and [dependency manifest](lean/lake-manifest.json) pin the build. The [audit](lean/Audit.lean) checks the graph-level statements and restricts transitive axiom dependencies of project theorems and axioms to `propext`, `Classical.choice` and `Quot.sound`.

### Computational checks

From the repository root on Linux with Python 3.10+ and a C++17 compiler named `g++`, run

```sh
python3 -B verify.py
```

The command checks the archived file hashes, reruns all 20 original checks and executes an additional implementation of the three contour certificates. It requires no Python packages, network calls or TeX installation. For the low-dimensional results alone, `python3 -B verify.py --core` uses only Python. Keep assertions enabled.

## What the calculation shows

Write $p$ for the fraction of vertices covered by dimers. Let $m_k$ be the coefficients of the pressure $M(p)=p/2+\sum_{k\ge 2}m_kp^k$, and $a_k$ the entropy corrections in the convention in Section 1 of the [manuscript](paper/Monomer-Dimer-Signs.pdf). They obey $m_k=1/k-(k-1)a_k$.

The proof bounds the effect of the first return to an already visited block in the tree of simple paths. It encloses the density along a contour and along a path connecting the contour to the low-activity expansion. The contour replay gives winding number two. For the rectangle, Lean proves this by adding changes of continuous argument on six pieces. For the circles, Lean forces a repeated density value by comparison with a quadratic. Two preimages of the same density, counted with multiplicity, obstruct the analytic pressure expansion. Continuation on the positive axis then forces each sign part to have the same radius $R<1$.

For either $c_k=m_k$ or $c_k=a_k$, define $c_k^\pm=\max(0,\pm c_k)$. The conclusion is

$$
\limsup_{k\to\infty}(c_k^+)^{1/k}
=\limsup_{k\to\infty}(c_k^-)^{1/k}=1/R>1.
$$

This gives exponential subsequences. The relative sign frequencies and the first negative indices on these three graphs are undetermined here.

## Where to check each claim

| Claim | Mathematical argument and evidence |
|---|---|
| Unit contacts, symmetry, separation and minimal dimensions under the gap hypothesis | Audit pp. 2–5, [coordinate verification](audit/dim26_hexref/proof.md) and [Lean geometry](lean/README.md#infinite-periodic-graphs) |
| Path-tree spectral representation, density and pressure limits | Audit p. 6, [graph theorems](lean/Virial/Thermodynamics.lean) and [Lean proof guide](lean/README.md#path-trees-and-thermodynamic-pressure) |
| Fixed-size matching counts and the same entropy coefficients | [Proof guide](lean/README.md#fixed-size-matching-entropy), [counting definition](lean/Virial/CanonicalVolumes.lean) and [three graph theorems](lean/Virial/CanonicalThermodynamics.lean) |
| Positive-axis continuation, Legendre entropy and coefficient identity | [Proof guide](lean/README.md#positive-axis-continuation-and-entropy), [paired series](lean/Virial/PhysicalSeries.lean) and [graph-level sign tests](lean/Virial/PhysicalSigns.lean) |
| First-return residual and internal paths | [Graph theorems](lean/Virial/GraphReturns.lean), [turn weights](lean/Virial/TurnWeights.lean) and [finite controls](checks/first_return.py) |
| Return tables and infinite remainder | [Certified return sums](lean/Virial/CertifiedReturns.lean), [density estimates](lean/Virial/CertifiedDensity.lean) and [independent half-walk counts](checks/walks.py) |
| Reference solutions and turn inputs | [Disk certificates](lean/Virial/DiskCertificates.lean), [parameter coverage](lean/Virial/ParameterCover.lean) and [integer replay](checks/reference.py) |
| Rounded residual costs and density-image disks | [Disk inclusion](lean/Virial/ImageLaw.lean), [boundary and access bounds](lean/Virial/ImagePath.lean), [lift refinement](lean/Virial/LiftRefinement.lean) and [second evaluation](checks/images.py) |
| Four-dimensional sign theorem | [Graph and physical signs](lean/Virial/FourSigns.lean), [density winding](lean/Virial/RectangleDensity.lean) and [exact analytic order sum](lean/Virial/RectangleCount.lean) |
| Both six-dimensional sign theorems | [Geometric and thermodynamic conclusions](lean/Virial/SixSigns.lean), [physical signs](lean/Virial/SixPhysical.lean) and [circle comparison](lean/Virial/CircleCriterion.lean) |
| Spectral comparison and analytic obstruction | Audit pp. 6–10, [four-dimensional proof](audit/dim26_analytic/certificate.md), [second calculation](audit/dim26_secondopinion/report.md) and [six-dimensional proof](audit/lead/proof.md) |
| New implementation of all three contours | [Method](docs/analysis.md) and [checkers](checks/) |
| Exact initial coefficients on separate large graphs | [Finite quotients](audit/dim26_base/sharp.md), [independent search](audit/dim26_congreview/review.md) and [rational values](audit/previous/verify.log) |
| Larger prescribed neighborhoods at a common ambient dimension | [Signed projection](audit/dim26_low/signed.md) and [normalization correction](audit/dim26_signedaudit/review.md) |
| Why the original placement can fail with parallel edges | [Explicit obstruction and criterion](audit/dim26_sqrt/audit.md) |

The [archived supplement](audit/README.md) preserves earlier stages of the work for comparison. Its first negative pairs $(a_{55},m_{83})$ and $(a_{25},m_{45})$ refer to the larger local-agreement constructions.

## Review

This AI-assisted project is open for external review. The [audit source](audit/Dimensions.tex) and [additional analysis](docs/analysis.md) describe the computational arguments. The formal proof uses [rectangle winding](lean/README.md#four-dimensional-sign-theorem) and [circle comparisons](lean/README.md#six-dimensional-sign-theorems).

Useful checks include auditing the first-return partition and the analytic continuation argument, testing the period symmetries and comparing the finite arithmetic with other implementations. For a discrepancy, please include the claim or file, the command and the smallest example or failed inequality you can isolate. Cite a specific commit when referring to this work.
