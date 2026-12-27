# Monomer–dimer virial signs in four and six dimensions

Can the virial coefficients and the entropy corrections of a regular bipartite lattice be negative infinitely often? This repository presents three periodic nearest-neighbor graphs for which a computer-assisted argument gives **both signs infinitely often in both series**.

[Read the 14-page audit](docs/Lunars-Dimension-Audit.pdf) · [Follow the proof](audit/Dimensions.tex) · [Reproduce the checks](docs/verification.md) · [Lean proofs and scope](lean/README.md) · [Review the additional calculation](docs/analysis.md)

**Lean proves both signs infinitely often for the virial and entropy-correction coefficients of all three graphs.** The [four-dimensional theorem](lean/Virial/FourSigns.lean) gives $0<R<0.9932$ for the virial radius. The [six-dimensional theorems](lean/Virial/SixSigns.lean) give $0<R<0.97$ for the degree-four lift and $0<R<0.94$ for the degree-five simplex graph. For each graph all four sign parts have root limsup $1/R$.

**Scope.** Each theorem includes both primitive placements, the thermodynamic limits and the physical series. The [rectangle proof](lean/README.md#four-dimensional-sign-theorem) counts exactly two zeros with multiplicity. The [circle proofs](lean/README.md#six-dimensional-sign-theorems) use a quadratic comparison. Lean identifies the [pressure entropy](lean/README.md#positive-axis-continuation-and-entropy) with the [fixed-size matching entropy](lean/README.md#fixed-size-matching-entropy). For any growing period quotients and $2i/v\to p\in[0,1)$, the number of matchings of size $i$ is eventually positive and its logarithm per vertex converges to $S(p)$. The project is AI-assisted and open for external review.

## Main examples

All bonds have length one. In the displayed placements the minimum distance across different blocks, after excluding bonds, is exactly $\sqrt 3$. The first and third graphs admit a second placement attaining $\sqrt{2+\sqrt 2}$.

| Site degree | Ambient space | Block | Sites in a primitive cell | Closest nonedge overall | Virial radius |
|---:|---|---|---:|---|---:|
| 4 | $\mathbb R^4$ | $K_{3,3}$ | 12 | $\sqrt{3/2}$ | $<0.9932$ |
| 4 | $\mathbb R^6$ | $K_{3,3}$ | 36 | $\sqrt{3/2}$ | $<0.9700$ |
| 5 | $\mathbb R^6$ | $K_{4,4}$ | 16 | $\sqrt{4/3}$ | $<0.9400$ |

Each point set has full-rank periods and a transitive group of Euclidean symmetries. Lean also proves that the [displayed cells are primitive](lean/Virial/Cells.lean). Its contact graph is connected, bipartite and regular. The two examples in six dimensions use separate point sets. The dimension lower bounds four and six require the specified induced blocks at their optimal global nonedge gap.

**Lean entry points.** [The two simplex constructions](lean/Virial/Sheared.lean) give each graph at both zero and fifteen degrees. [The tilted lift](lean/Virial/Tilted.lean) and [its untilted version](lean/Virial/Twisted.lean) give degree four in six dimensions. Each [realization](lean/Virial/Periodic.lean) identifies unit distance with adjacency, excludes shorter distances and proves both nonedge minima are attained. See the [theorem map](lean/README.md#infinite-periodic-graphs) for the precise statements.

The target statements are I.4 and II.3 in [Federbush, *Four Amazing Positivities with Dimers/i-Matchings*](https://arxiv.org/abs/2105.10772). We use the [periodic graph definition of a lattice](https://arxiv.org/abs/1712.00613). Positivity on the standard hypercubic grids remains a separate question.

## Reproduce

From the repository root on Linux with Python 3.10+ and a C++17 compiler named `g++`, run

```sh
python3 -B verify.py
```

The command checks the archived file hashes, reruns all 20 original checks and executes an additional implementation of the three contour certificates. It requires no Python packages, network calls or TeX installation. For the low-dimensional results alone, `python3 -B verify.py --core` uses only Python. Keep assertions enabled.

## What the calculation shows

Write $p$ for the fraction of vertices covered by dimers. Let $m_k$ be the coefficients of the pressure $M(p)=p/2+\sum_{k\ge 2}m_kp^k$, and $a_k$ the entropy corrections in the convention on page 6. They obey $m_k=1/k-(k-1)a_k$.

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

Useful checks include auditing the first-return partition and the analytic continuation argument, testing the period symmetries and comparing the finite arithmetic with other implementations. For a discrepancy, please include the claim or file, the command and the smallest example or failed inequality you can isolate. Cite a specific commit when referring to this work.
