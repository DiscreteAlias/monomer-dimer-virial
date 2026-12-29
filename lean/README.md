# Lean proofs for monomer–dimer signs and spectral recovery

[Research audit](../docs/Lunars-Dimension-Audit.pdf) · [Main implications](Virial/PhysicalSigns.lean) · [Axiom check](Audit.lean) · [Computational replay](../docs/verification.md)

**Lean proves the infinite periodic geometry, path-tree spectral representation and thermodynamic pressure for all three graphs.** Both Euclidean placements of each graph give the same pressure and [fixed-size matching entropy](#fixed-size-matching-entropy). Lean proves their [normalization and continuation](#positive-axis-continuation-and-entropy). Lean also proves the [first-return estimates and per-exit weights](#first-returns-and-turn-weights) on the actual path trees. The [return tables and infinite remainder](#certified-return-tables-and-half-walk-tail) give explicit bounds for the three graphs. Lean verifies the [reference solutions and turn inputs](#reference-equations-on-parameter-disks) and the [density-image disks](#density-image-disks), including the finite access segments. The [four-dimensional](#four-dimensional-sign-theorem) and [six-dimensional](#six-dimensional-sign-theorems) sign theorems have no remaining hypotheses.

The finite-graph results cover [random bipartite graphs](#finite-random-bipartite-graphs) and [one-count spectral recovery](#one-count-spectral-recovery) for uniform random lifts.

## Check this revision

With Elan available, run from the repository root

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The [toolchain](lean-toolchain) uses Lean 4.28.0. The [manifest](lake-manifest.json) pins mathlib and its transitive dependencies. The first build downloads these dependencies. The [Lean workflow](../.github/workflows/lean.yml) compiles the library and runs the audit. The [other workflow](../.github/workflows/verify.yml) runs the original Python and C++ calculations and the additional enclosure implementation.

[Audit.lean](Audit.lean) prints the types of the key theorems, then inspects the transitive axioms of imported theorems and axioms in the `Virial` namespace. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A proof using a placeholder or native reduction would fail this check. The reported declaration count includes auxiliary declarations. It does not measure how much of the mathematical project is finished.

## What is proved

### Finite blocks and dimension bounds

Let $n>1$. Each cross-part distance of a unit $K_{n,n}$ is one. If each same-part distance is at least $g\ge0$, then $g\le\sqrt{n/(n-1)}$. Equality forces a common centroid, two regular simplices of squared radius $1/2$, and orthogonal direction spaces.

| Module | Statements |
|---|---|
| [BlockGeometry](Virial/BlockGeometry.lean) | `global_bound`, `optimal_block`, `differences_orthogonal` and the interblock upper bound |
| [Dimension](Virial/Dimension.lean) | `dimension_bound` gives $2(n-1)$ as a lower bound for ambient dimension under equality. The $n=3,4$ corollaries give four and six. |
| [Examples](Virial/Examples.lean) | `k33_example` and `k44_example` construct single blocks attaining the two lower bounds with explicit coordinates. |
| [Radial](Virial/Radial.lean) | `optimal_interblock_rigidity` characterizes a unit external match meeting the local $\sqrt{2+\sqrt2}$ threshold by a radial direction. `radial_witness` constructs that one point. |

### Infinite periodic graphs

The statements below are unconditional. The final two columns show **squared** distances, in units where each edge has length one. Both minima exclude bonds. The global minimum also excludes the diagonal.

| Degree | Space | Sites per cell | Placement and theorem in Virial | Global | Between blocks |
|---:|---|---:|---|---:|---:|
| 4 | $\mathbb R^4$ | 12 | [Radial · Crystal.four](Virial/Crystals.lean) | $3/2$ | $2+\sqrt2$ |
| 4 | $\mathbb R^4$ | 12 | [15° · Crystal.Shear.four](Virial/Sheared.lean) | $3/2$ | $3$ |
| 5 | $\mathbb R^6$ | 16 | [Radial · Crystal.six](Virial/Crystals.lean) | $4/3$ | $2+\sqrt2$ |
| 5 | $\mathbb R^6$ | 16 | [15° · Crystal.Shear.six](Virial/Sheared.lean) | $4/3$ | $3$ |
| 4 | $\mathbb R^6$ | 36 | [Untilted lift · Hex.six](Virial/Twisted.lean) | $3/2$ | $5/2$ |
| 4 | $\mathbb R^6$ | 36 | [Tilted lift · Hex.Tilt.six](Virial/Tilted.lean) | $3/2$ | $3$ |

[Periodic.lean](Virial/Periodic.lean) defines the common statement `Virial.Realization`. Each point set is infinite. The placement is injective, distinct sites are at least one unit apart and adjacency is equivalent to distance one. The graph is connected, bipartite and regular. The proof gives a lower bound over **all** translates and exhibits a pair attaining each minimum.

For any two sites there is an isometry of the entire Euclidean space that maps one to the other and preserves the whole point set bijectively. [Actions.lean](Virial/Actions.lean) derives the corresponding graph automorphism and identifies the integer rank of the period group with the real dimension of the ambient space using mathlib's lattice theorem.

The [cell description](Virial/Periodic.lean) gives an additive translation map whose image spans the space and has a positive lower bound on nonzero lengths. `Cell.translated` proves invariance of the point set. `Cell.unique` uses injectivity to give a unique representative and shift for each point. The [joint statements](Virial/Cells.lean) prove that each displayed lattice is the **full group of translations** preserving its point set. This determines the primitive cell sizes. The transitivity argument only needs a subgroup of the other Euclidean symmetries.

#### Why the periods are primitive

The [translation criterion](Virial/Primitive.lean) uses one directed unit bond. Every translation preserving the point set must send this bond to a copy with the same displacement. If its possible starting points form a single orbit of the proposed lattice, every translation is already in the lattice. The argument works without assuming that a translation preserves the chosen blocks.

[The simplex proof](Virial/CrystalPrimitive.lean) distinguishes the bond by projecting onto the base simplex vector. The [untilted](Virial/HexPrimitive.lean) and [tilted](Virial/TiltPrimitive.lean) proofs distinguish a directed external bond at phase zero. The primitive-cell statements are `Virial.Crystal.primitive_four`, `Virial.Crystal.primitive_six` and `Virial.Hex.primitive_six`.

#### How the constructions fit together

- **Shared graph.** [Network](Virial/Network.lean) gives a complete bipartite block at each center. The external mate is an involution. The neighbors are indexed by one extra choice in addition to the $n$ opposite ports. The two-coloring combines the center side with the port half.
- **Two simplex factors.** [Crystal](Virial/Crystal.lean) uses a group generated by color differences. [Frames](Virial/Frames.lean) derives spanning frames from optimal finite blocks. [PeriodGap](Virial/PeriodGap.lean) reduces arbitrary integer data to short-vector cases, including the exceptional pair of negative triangle vertices. [Contacts](Virial/Contacts.lean) and [Attainment](Virial/Attainment.lean) prove the radial bounds. [Symmetry](Virial/Symmetry.lean) extends color permutations and implements translations and inversion.
- **Shear.** [Shear](Virial/Shear.lean) defines the change of centers. [ShearBonds](Virial/ShearBonds.lean) treats generator displacements, [ShearFar](Virial/ShearFar.lean) the remaining translates, and [ShearSymmetry](Virial/ShearSymmetry.lean) the isometries that commute with the factor exchange. Each [joint theorem](Virial/Sheared.lean) uses one frame and one adjacency relation for both placements.
- **Six-dimensional triangle lift.** [Hex](Virial/Hex.lean) specifies three Eisenstein coordinates. [HexNetwork](Virial/HexNetwork.lean) exhibits six words generating the translations and reaches every phase. [HexFiber](Virial/HexFiber.lean) and [HexNorm](Virial/HexNorm.lean) constrain the short displacements. [HexSpace](Virial/HexSpace.lean) converts the doubled squared distances into physical units. [HexPeriods](Virial/HexPeriods.lean), [HexContacts](Virial/HexContacts.lean) and [HexSymmetry](Virial/HexSymmetry.lean) handle the untilted endpoint of the [supplement](../audit/dim26_hexref/proof.md).
- **Tilt.** [Tilt](Virial/Tilt.lean) uses the first parameter choice on page 5 of the audit. [TiltMetric](Virial/TiltMetric.lean) separates horizontal and vertical costs. [TiltFar](Virial/TiltFar.lean), [TiltBonds](Virial/TiltBonds.lean), [TiltVertical](Virial/TiltVertical.lean) and [TiltContacts](Virial/TiltContacts.lean) prove that only the prescribed contacts remain. [TiltSymmetry](Virial/TiltSymmetry.lean) lifts the integer actions to ambient isometries for these offsets. The graph is exactly the same `Hex.wiring.graph` as for the untilted placement.

The finite checks on labels and phases use kernel reduction. The arguments about translations range over infinite groups. The [archived report](../docs/Lunars-Dimension-Audit.pdf) predates these Lean results.

### Path trees and thermodynamic pressure

The three unconditional results in [Thermodynamics](Virial/Thermodynamics.lean) use the same graph and period maps as the geometry proofs. Each result covers both placements. For any root, **the same operator, probability measure, virial series and entropy correction work for both placements**.

| Theorem in Virial | Sites per cell | Degree $D$ | Support contained in | First moment |
|---|---:|---:|---|---:|
| `Crystal.thermodynamics_four` | 12 | 4 | $[0,12]$ | 4 |
| `Crystal.thermodynamics_six` | 16 | 5 | $[0,16]$ | 5 |
| `Hex.thermodynamics_six` | 36 | 4 | $[0,12]$ | 4 |

**Finite quotients and their limits.** For a period lattice $L$, [Volume](Virial/PeriodQuotient.lean) identifies precisely those sites differing by an element of $kL$ and takes the images of the original edges. Lean constructs these finite quotients for every integer $k\ge6$. The [limit theorem](Virial/VolumeLimit.lean) allows any sequence of these multipliers tending to infinity. For a quotient with $v$ vertices, [Matching](Virial/Matching.lean) defines $Z_k(t)$ by summing $t^{|M|}$ over matchings $M$. For every real activity $t\ge0$, the fraction of covered sites and the pressure per vertex satisfy

$$
p_k(t)\longrightarrow\int\frac{ty}{1+ty}\,d\nu(y),
\qquad
\frac{\log Z_k(t)}{v}\longrightarrow\frac12\int\log(1+ty)\,d\nu(y).
$$

**Where the measure comes from.** [Branches](Virial/Branches.lean) builds the tree of simple paths. Words outside that tree are isolated in the ambient Hilbert space. With $n=D-1$, [PathOperator](Virial/PathOperator.lean) proves self-adjointness, the bound $\lVert A\rVert\le2\sqrt n$ and oddness of the root Green function. [SpectralMeasure](Virial/SpectralMeasure.lean) constructs the vector measure using continuous functional calculus and the Riesz representation theorem, then squares the spectral parameter. [RootLaw](Virial/RootLaw.lean) gives the support bound above and $\int y^j\,d\nu=\lVert A^j e_{\varnothing}\rVert^2$ for every $j\ge0$.

**Why the limits hold.** [BranchMessage](Virial/BranchMessage.lean) lifts the exact vacancy recurrence to the tree. A quotient with $k\ge2m+6$ satisfies that recurrence through depth $m$ at every root. [CavityBound](Virial/CavityBound.lean) bounds the squared error against the infinite resolvent column by a constant times $(1-1/(1+tD))^m$ for every $t>0$. This gives [density convergence](Virial/DensityLimit.lean). The finite pressure derivative $p_k(t)/(2t)$ lies between zero and $D/2$, so [dominated convergence](Virial/MatchingLimit.lean) recovers the pressure starting at zero.

**Finite-size error.** For $m\ge0$, $k\ge2m+6$ and $t\ge0$, [MatchingTaylor](Virial/MatchingTaylor.lean) and [PressureError](Virial/PressureError.lean) also give

$$
|p_k(t)-p(t)|\le(tD)^{m+1},
\qquad
\left|\frac{\log Z_k(t)}v-P(t)\right|\le\frac{(tD)^{m+1}}{2(m+1)}.
$$

Here $p$ and $P$ are the density and pressure limits above. This estimate controls the order of the error at zero. The contraction argument gives convergence even when $tD\ge1$.

**Analytic functions.** For $\operatorname{Im}\lambda>0$, write $G(\lambda)$ for the diagonal entry at the root of $(\lambda I-A)^{-1}$. In [Transform](Virial/Transform.lean) and [SpectralPressure](Virial/SpectralPressure.lean), Lean proves holomorphy and the identities

$$
g(\lambda)=1-\lambda G(\lambda)=\int\frac{y}{y-\lambda^2}\,d\nu(y),
\qquad
V(\lambda)=\frac12\int\log(1-y/\lambda^2)\,d\nu(y),
\qquad
V'(\lambda)=-\frac{g(\lambda)}{\lambda}.
$$

The logarithm is principal. At $\lambda=i/\sqrt t$ for $t>0$ these functions recover the two physical limits. [SpectralActivity](Virial/SpectralActivity.lean) fixes the additive constant by $V(\lambda)\to0$ at infinity and proves analyticity of the activity pressure near zero. The derivative of density with respect to activity there is $D$. [PressureGerm](Virial/PressureGerm.lean) uses the analytic inverse to give a local analytic pressure $M$ in density with $M(0)=0$ and $M(g(\lambda))=V(\lambda)$ for all sufficiently large $\lvert\lambda\rvert$ in the upper half-plane.

**Real virial coefficients.** [RealValues](Virial/RealValues.lean) exhibits real densities accumulating at zero where the pressure is real. [RealExpansion](Virial/RealExpansion.lean) uses the identity theorem to get a real coefficient sequence. [VirialExpansion](Virial/VirialExpansion.lean) proves that its radius is positive and that its series gives the thermodynamic pressure at small positive activities. For every sufficiently large $\lambda$ in the upper half-plane, the series composed with $g$ agrees with $V$ on a neighborhood of $\lambda$.

### Positive-axis continuation and entropy

[PhysicalSeries](Virial/PhysicalSeries.lean) records one pair of real sequences $m,a$ for each root of each graph. The graph theorems give the two pressure limits and this pair for the same measure. The field `identity` is proved from Taylor expansions before any contour hypothesis is introduced.

**Range of density.** [Vacancy](Virial/Vacancy.lean) truncates the simple-path recursion with terminal value one. Prohibiting a vertex increases the vacancy on the opposite color and decreases it on the same color. Let $v_j$ be the value at a root at depth $j$. Transitivity makes the unmodified value the same at every neighbor. Comparing the modified neighbor terms to that value gives

$$
v_{j+1}(1+tD v_j)\le 1
\quad\Longrightarrow\quad tD(1-p(t))^2\le p(t).
$$

The implication uses the resolvent column estimate at both depths. [RealActivity](Virial/RealActivity.lean) gives $p'(t)=\int y/(1+ty)^2\,d\nu(y)>0$. For $0<p<1$, the trial activity $1/[D(1-p)^2]$ reaches density at least $p$. [Legendre](Virial/Legendre.lean) proves $p(t)<1$ at finite nonnegative activity and $p(t)\to1$ as $t\to\infty$. This path-tree argument avoids choosing matchings in the period quotients. For a stronger bound in the finite vertex-transitive bipartite setting see [Csikvári, Propositions 2.9 and 2.10](https://arxiv.org/abs/1407.5409).

**A single physical inverse.** The pressure $P$ and density are analytic on an open activity interval containing $[0,\infty)$. The inverse $z(p)$ and $M(p)=P(z(p))$ are analytic at each point of $[0,1)$. [PositiveAxis](Virial/PositiveAxis.lean) identifies the real Taylor series with the earlier complex pressure germ using positive densities tending to zero. The identity theorem then gives agreement on the whole interval $0<p<R$ whenever $0<R<1$ and the radius is at least $R$. This proves `Continues m R` even at the radius itself. Convergence of the Taylor series at the endpoint is unnecessary.

**Entropy.** For $0<p<1$, the unique minimizer of $P(t)-(p/2)\log t$ over $t>0$ is $z(p)$. [Entropy](Virial/Entropy.lean) proves that the value $S(p)$ has derivative $-\tfrac12\log z(p)$. Subtract the elementary part of [Federbush, equation (1)](https://arxiv.org/abs/2105.10772) and write the correction as $A$.

$$
S(p)=\tfrac12[p\log D-p\log p-2(1-p)\log(1-p)-p]+A(p).
$$

Since $U(p)=2P'(z(p))$ satisfies $z(p)U(p)=p$ and $U(0)=D$, the formula

$$
A(p)=M(p)+\tfrac p2(\log U(p)-\log D)+(1-p)\log(1-p)+\tfrac p2
$$

is analytic at zero. Its Taylor coefficients $a_k$ give the physical correction at small positive densities. The same continuation argument works for this correction throughout the positive interval below one.

**Coefficient extraction.** [EntropySeries](Virial/EntropySeries.lean) differentiates a convergent power series and multiplies by the variable. The resulting coefficient in degree $k$ is $k a_k$. The values and derivatives at zero, together with uniqueness applied to $M=A-pA'-\log(1-p)-p/2$, give

$$
a_0=a_1=m_0=0,\qquad m_1=\tfrac12,\qquad
m_k=\frac1k-(k-1)a_k\quad(k\ge 2).
$$

For a small arithmetic cross-check run `python3 -B -m checks.entropy` from the repository root. The [standalone check](../checks/entropy.py) shares the replay's center translations and enumerates the simple site paths to depth ten. It reverts the density series, integrates the pressure and subtracts the elementary entropy before testing the identity. It gives $(m_2,a_2)=(7/16,1/16)$ in degree four and $(9/20,1/20)$ in degree five. The Lean identity holds for every $k\ge2$.

### Fixed-size matching entropy

Let $C_j(i)$ be the number of matchings of exactly $i$ edges on a quotient with $v_j$ vertices. Each matching is an unordered set of disjoint unordered edges. Use either primitive placement, any sequence of period multipliers $k_j\ge6$ tending to infinity and any choice of quotient representatives. For **every** sequence of nonnegative integers $i_j$ with $2i_j/v_j\to p$ and $0\le p<1$, Lean proves eventual positivity of $C_j(i_j)$ and

$$
\lim_{j\to\infty}\frac{\log C_j(i_j)}{v_j}
= S(p)
= \begin{cases}
P(z(p))-\frac p2\log z(p) & 0<p<1,\\
0 & p=0 .
\end{cases}
$$

[CanonicalVolumes](Virial/CanonicalVolumes.lean) defines `CountsAt` using only finite graphs and their counts. `CanonicalLimits.equivalence` says a value satisfies this definition if and only if it equals the pressure entropy. [VolumeGrowth](Virial/VolumeGrowth.lean) proves $v_j\to\infty$ by projecting arbitrarily many distinct vertices injectively. Thus $i_j=\lfloor pv_j/2\rfloor$ always gives a test sequence. The existence of quotients at every multiplier and uniqueness of the limit make the converse meaningful.

**Finite step.** [MatchingCounts](Virial/MatchingCounts.lean) extracts the recurrence for $C(i)$ from the vertex deletion identity for $Z(t)=\sum_i C(i)t^i$. For the counts $B(i)$ after deleting a vertex, [CountInterlace](Virial/CountInterlace.lean) proves, for $j\le i$,

$$
B(i)C(j)\le C(i)B(j),\qquad C(i+1)B(j)\le C(j+1)B(i).
$$

When $C(i+1)>0$, a submatching of size $j$ leaves a spare vertex. Deleting that vertex gives $B(j)>0$, so the two inequalities imply $C(i+1)C(j)\le C(j+1)C(i)$. [TiltedCounts](Virial/TiltedCounts.lean) deduces that $C(i)t^i$ at any intermediate size is at least the smaller endpoint weight for $t>0$.

**From three pressures to one count.** Write $F(x)=(\log Z(e^x)-ix)/v$ and $\ell=\log(v+1)/v$. Replacing the partition sum by its largest term loses at most $\ell$ per vertex. For $\delta>0$, suppose both $F(x-\delta)$ and $F(x+\delta)$ exceed $F(x)+\ell$. The maximizing sizes at the displaced activities then bracket $i$. Each log weight after subtracting $ix$ and dividing by $v$ has slope of absolute value at most one for these sizes. Moving both back to $x$ and applying the intermediate weight bound gives the estimate in [CanonicalBounds](Virial/CanonicalBounds.lean)

$$
C(i)>0,\qquad F(x)-\delta\le\frac{\log C(i)}v\le F(x).
$$

For $0<p<1$, set $x=\log z(p)$. The strict limiting minimum and $\ell\to0$ eventually give both comparisons for each fixed $\delta>0$. [CanonicalLimit](Virial/CanonicalLimit.lean) passes to the limit and lets $\delta$ decrease to zero. At $p=0$ one increasing pair of limiting pressure values gives feasibility. Integrality supplies the lower bound zero and arbitrarily small positive activities give the upper bound. [FullRange.fixed_size](Virial/CanonicalEntropy.lean) works for any growing finite vertex sets with the stated pointwise pressure limit. The graph applications establish that hypothesis on the period quotients.

**Graph applications.** [CanonicalThermodynamics](Virial/CanonicalThermodynamics.lean) retains the root law, the physical series and all four sign estimates. For small positive $p$, `CanonicalLimits.expansion` gives the counting limit as the elementary entropy plus $\sum_k a_k p^k$ for exactly the same $a_k$.

| Theorem in `Virial` | Dimension | Degree | Sites per cell |
|---|---:|---:|---:|
| `Crystal.canonical_four` | 4 | 4 | 12 |
| `Hex.canonical_six` | 6 | 4 | 36 |
| `Crystal.canonical_six` | 6 | 5 | 16 |

The [finite controls](../checks/canonical.py) enumerate all labelled simple graphs through five vertices. The [archived argument](../audit/previous/entropy.md) instead uses finite-volume minimizers and real-rootedness. The Lean proof uses deletion and pointwise pressure convergence.

### From a contour to signs

The two graph-level tests are in [PhysicalSigns](Virial/PhysicalSigns.lean), in the namespace `Virial.Spectral.PhysicalSeries`. Each takes the physical series and the matching root law from [Thermodynamics](Virial/Thermodynamics.lean).

- `four_signs_of_contour` uses a finite sum of analytic zero orders at least two inside a bounded, convex, open set. The proof handles both two distinct preimages and a critical preimage.
- `four_signs_of_circle` uses the reference density, scalar-product margin and error hypotheses for the two circles in [the audit](../audit/lead/proof.md). A holomorphic quotient and the maximum modulus principle force a repeated fiber.

[Access](Virial/Access.lean) extends any connected access set meeting height $H>0$ by the whole half-plane above that height, provided $D/H^2<\rho$. Factoring $y-\lambda^2$ shows both factors have modulus at least $\operatorname{Im}\lambda$. Hence $|g(\lambda)|\le D/(\operatorname{Im}\lambda)^2$. At $H=8$ the bounds are $1/16$ for degree four and $5/64$ for degree five, which suffice for all three cutoffs. The extended set contains a starting point where the pressure germ is valid. [ImageAccess](Virial/ImageAccess.lean) proves the finite access bounds, connectedness, positive height and inclusion of the initial point and height-eight endpoint.

Both tests produce $0<R<\rho\le1$, where $R$ is the actual virial radius and $\rho$ the proposed cutoff. The positive-radius proof and the strict upper bound justify passing from the extended real radius to a finite real number before applying continuation and Pringsheim. For each of $c=m,-m,a,-a$, they give

$$
\limsup_{k\to\infty}(\max(0,c_k))^{1/k}=1/R.
$$

For every $1<q<1/R$ they also give a strictly increasing sequence of indices $k_j$ with $q^{k_j}<c_{k_j}$.

| Module | Argument |
|---|---|
| [Pressure](Virial/Pressure.lean) | Spectral integral sign, injectivity on a convex set, the chain rule at a critical point and analytic continuation from a germ |
| [Multiplicity](Virial/Multiplicity.lean) | From analytic orders to a repeated fiber, and from frontier bounds to interior bounds |
| [Circle](Virial/Circle.lean) | From the positive scalar product with the quadratic comparison to a repeated fiber |
| [Pringsheim](Virial/Pringsheim.lean) | A nonnegative real scalar series of finite positive radius cannot continue analytically through its positive endpoint. The proof shifts the center and regroups nonnegative terms. |
| [SignRadii](Virial/SignRadii.lean) and [Signs](Virial/Signs.lean) | Radius equality for the sign parts, rate estimates and the coefficient transfer $m_k=1/k-(k-1)a_k$ |
| [Consequences](Virial/Consequences.lean) | Equality of complex and real scalar radii, and the abstract implications before specialization to physical coefficients |

### Four-dimensional sign theorem

[FourSigns](Virial/FourSigns.lean) proves `Virial.Crystal.signs_four` for the degree-four simplex graph in four dimensions. The two primitive placements have 12 sites per cell. [SignedThermodynamics](Virial/SignedThermodynamics.lean) packages the common physical and limit statements in both dimensions. Their common graph has thermodynamic density and pressure limits with a virial radius $0<R<9932/10000$. Each of $m,-m,a,-a$ exceeds $(2500/2483)^k$ along its own strictly increasing sequence of indices, by `Virial.Spectral.FourSigns.at_cutoff`.

**The actual density winds twice.** The [rectangle](Virial/FourRectangle.lean) has open interior $(2.218,2.392)\times(0.116,0.210)$ in real and imaginary coordinates. Put $w=g(z)-p$ with $p=0.3495+0.9i$. Start at the upper left and move counterclockwise. Split the bottom and right sides at their midpoints. The [table](Virial/RectangleTable.lean) checks 1,355 certified boundary rows on the closed pieces, including both branches at each midpoint. The 16 access rows are checked by [ImageAccess](Virial/ImageAccess.lean).

| Parameter piece | Continuous argument from | Sign of $\Im w$ at the next branch change |
|---|---|---|
| West, down | $\log w$ | Positive at the southwest corner |
| South, first half | $\log(-w)$ | Negative at the south midpoint |
| South, second half and east, first half | $\log w$ | Positive at the east midpoint |
| East, second half and north | $\log(-w)$ | Negative at the northwest corner |

A constant added to $\log(-w)$ makes it a logarithm of $w$ and cancels from each increment. [SlitDisk](Virial/SlitDisk.lean) proves the required branch is valid everywhere in each translated image disk. [RectangleCover](Virial/RectangleCover.lean) transfers the signs and cuts to the actual density. At a switch in the upper half-plane $\arg(-w)=\arg w-\pi$. In the lower half-plane $\arg(-w)=\arg w+\pi$. The four changes contribute $\pi$ each to the telescoping sum. [RectangleTurns](Virial/RectangleTurns.lean) thus gives $4\pi$ in total.

**From winding to multiplicity.** [LogChange](Virial/LogChange.lean) proves that any two continuous logarithms give the same increment on a piece. [RectangleWinding](Virial/RectangleWinding.lean) adds increments on products and uses a continuous logarithm on the filled rectangle to prove zero winding for a nonvanishing function. The linear factor $z-a$ winds once for each interior $a$. [ZeroExtraction](Virial/ZeroExtraction.lean) proves finiteness of the zero set and removes a factor with its full analytic order while preserving all other orders. Induction gives the [argument principle on this rectangle](Virial/RectangleCount.lean).

[RectangleDensity](Virial/RectangleDensity.lean) applies the argument to every compatible root law. The theorem `Virial.Rect.four_count` exhibits the **entire** finite fiber in the open rectangle and proves that its analytic orders sum to exactly two. This permits two simple zeros or one double zero. The [physical implication](Virial/FourSigns.lean) checks the sector inequality and the join to the access segment at $2.305+0.210i$ and applies `four_signs_of_contour`.

### Six-dimensional sign theorems

The [two theorems](Virial/SixSigns.lean) include both primitive realizations and `SignedThermodynamics`. For any chosen root, one measure gives the density and pressure limits for both placements. The associated physical coefficient sequences satisfy the [four sign estimates](#from-a-contour-to-signs). Each sequence therefore has infinitely many positive and infinitely many negative terms, with exponential growth along subsequences of each sign.

| Theorem | Graph in dimension six | Primitive cell | Virial radius |
|---|---|---:|---|
| `Virial.Hex.signs_six` | Degree-four lift, original and tilted | 36 sites | $0<R<97/100$ |
| `Virial.Crystal.signs_six` | Degree-five simplex graph, original and sheared | 16 sites | $0<R<94/100$ |

`Virial.Spectral.FourSigns.at_cutoff` makes the rate explicit. For each of $m,-m,a,-a$ there is a strictly increasing sequence of indices $k$ on which the coefficient exceeds $(100/97)^k$ on the lift or $(50/47)^k$ on the degree-five graph. Each sign can have its own sequence of indices.

**Directional comparison.** Write $z=c+bu$ on a parameter circle with $b=0.06$ and $|u|=1$. [DirectionGrid](Virial/DirectionGrid.lean) computes a disk for $\alpha(z-c)^2$ on the entire parameter disk. On the circle this expression is $\gamma u^2$ with $\gamma=\alpha b^2$. For target $p$ the [disk estimate](Virial/DirectionBound.lean) and [kernel checks](Virial/DirectionTables.lean) give

$$
\Re\big((g(z)-p)\overline{\gamma u^2}\big)>\delta.
$$

The lift uses $\alpha=1+2i$ and $\delta=4\cdot10^{-8}$ on 764 arcs. The degree-five graph uses $\alpha=i$ and $\delta=6\cdot10^{-6}$ on 256 arcs. These reserves include the uncertainty of the [density-image disks](#density-image-disks). The [comparison notes](../docs/analysis.md#5-directional-comparison-on-the-circles) distinguish the scaled estimates from the midpoint calculation.

**Coverage and application.** [CircleDirections](Virial/CircleDirections.lean) rotates each unit vector into the first quadrant and inverts the quarter arc there. [DirectionCover](Virial/DirectionCover.lean) uses the certified partition to obtain both the direction and modulus bounds from the same row. [SixBoundary](Virial/SixBoundary.lean) applies this argument to the actual root density. [CircleCriterion](Virial/CircleCriterion.lean) proves the access segment meets the circle at its top. It invokes `four_signs_of_circle` with the actual boundary density as the comparison function and zero **additional** error. [SixPhysical](Virial/SixPhysical.lean) checks the sector, height and radius inequalities and proves the sign conclusions for any compatible physical series on the two graphs.

### First returns and turn weights

[GraphReturns](Virial/GraphReturns.lean) applies the estimate to the actual root operator in each [thermodynamic theorem](Virial/Thermodynamics.lean). The same graph covers both placements. The three entry points are in `Virial.FirstReturn`. The two trial amplitudes match the [numerical replay](../checks/error.py).

| Theorem | Graph | $\alpha$ | $\beta$ | Estimate |
|---|---|---:|---:|---|
| `four` | Degree 4 in $\mathbb R^4$ | $.420-.100i$ | $.100-.050i$ | Split by turn |
| `lift` | Degree 4 in $\mathbb R^6$ | $.380-.110i$ | $.074-.107i$ | Joint cost |
| `five` | Degree 5 in $\mathbb R^6$ | $.350-.140i$ | $.064-.058i$ | Joint cost |

**Inputs and conclusion.** Fix $z=\lambda$ with $\eta=\operatorname{Im}z>0$. The [reference equations](Virial/ReturnBlock.lean) for $G,h,b_j$ have the following division-free form. It suffices to supply any solution with $A<1$ as defined below.

$
zG=1+Gh+nGb_1,\qquad zh=1+nhb_1,\qquad
zb_j=1+b_jh+(n-\lceil j/2\rceil)b_jb_{j+1}\quad(1\le j<2n).
$

The last coefficient of $b_{2n}$ vanishes. Lean bounds the difference $|g_X(z)-(1-zG)|$. Each bound uses the supremum of nonnegative, finite-depth return sums on the actual center wiring. [ReturnCosts](Virial/ReturnCosts.lean) defines those suprema and the finite local maxima. The graph theorems do not require a supplied residual bound or a numerical return table.

**Local flux argument.** [ReturnDisk](Virial/ReturnDisk.lean) compares the actual resolvent column $u$ and a trial column $f$ on one edge. Write $v,p$ for the respective parent values. A disk $(c,s)$ certifies

$
|up-vf+c|\le s+\operatorname{Im}((v-p)\overline{(u-f)}).
$

At the root the two parent values are one, so the flux term vanishes. The column equation and completion of a square let a node add the disks of its children and one atom $(fr+ir^2/(2\eta),|r|^2/(2\eta))$ for its residual $r$. [ReturnFlux](Virial/ReturnFlux.lean) proves that the unmodified column has nonnegative flux on every branch by square summability, including at arbitrary depth. This gives a terminal inequality on the infinite tree.

**What a cut costs.** [ReturnPorts](Virial/ReturnPorts.lean) identifies the genuine children by removing visited ports. [ReturnCases](Virial/ReturnCases.lean) proves the exact count $k$ of children at a return and an upper bound $T$ on the number of children of each of those $k$ sites. Thus the padded total is $kT$. In both six-dimensional examples $k\le n$ and $T=n$ suffices. In four dimensions an ordinary earlier passage gives $k\le2$ and $T=2$. Only immediate departure from the root needs the additional pairs $(k,kT)=(2,6),(3,6)$.

The missing child costs the atom at $f=1,r=h$. An available child uses trial values $\alpha$ and $\beta$ in the next two levels. With $a=h-\alpha$, $b=z\alpha-1-k\beta$, $w=z\beta-\alpha$, [TrialResidual](Virial/TrialResidual.lean) gives

$
c=a+\alpha b+k\beta w+\frac{i}{2\eta}(a^2+b^2+kw^2+kT\beta^2),
\qquad
s=\frac{|a|^2+|b|^2+k|w|^2+kT|\beta|^2}{2\eta}.
$

[ReturnResidual](Virial/ReturnResidual.lean) proves the padding step. Each extra zero-trial atom has radius equal to the modulus of its center, so enlarging the total preserves the disk inequality. [ReturnFork](Virial/ReturnFork.lean) charges the bridge while retaining all of the parent's internal continuations. For the coarse access test, setting both trial values to zero gives the bound $|h|+(1+|h|^2)/\eta$.

**Per-exit multiplicities.** [TurnWeights](Virial/TurnWeights.lean) sums the legal paths by erasure, and [ReturnBlock](Virial/ReturnBlock.lean) applies that recurrence to the actual path tree. For one specified exit, odd lengths go to the opposite half and even lengths stay on the same half.

| Block | $j=1$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $K_{3,3}$ | 1 | 3 | 4 | 6 | 4 | 0 | 0 |
| $K_{4,4}$ | 1 | 4 | 9 | 24 | 36 | 48 | 36 |

Write $d_j$ for the entries in the row and $p_j=\prod_{\ell=1}^j b_\ell$. Let $O,S$ be the odd and even sums of $d_j|p_j|^2$. The mass turn weights are $o=|h|^2O$ and $s=|h|^2S$. The phase weights $o',s'$ use the modulus of each sum of $d_j h^2 p_j^2$. Define

$
Z=nO+(n-1)S,\quad A=|h|^2 Z,\quad P=\frac{1+Z}{1-A}.
$

**Grouping and taking the limit.** [FirstHit](Virial/FirstHit.lean) keeps the costs of the previously visited blocks fixed. On arrival at a fresh block it sums every legal internal continuation for each departure label. Linearity separates the contributions from previously recorded centers and the new target. [ReturnComparison](Virial/ReturnComparison.lean) takes absolute values only after this grouping and proves the seam restriction. The majorant counts nonbacktracking center words, weighting each of the $L-1$ interior turns of a length-$L$ return. It can include words with earlier collisions.

[ReturnPrefix](Virial/ReturnPrefix.lean) and [ReturnLimit](Virial/ReturnLimit.lean) send the artificial bridge frontier to infinity. For ordinary and exceptional departure budgets $B,E$ the density error is at most $|z||G|^2(E+(P-1)B)$. With $W,W'$ the mass and phase word bounds respectively, [ReturnBounds](Virial/ReturnBounds.lean) gives the two forms used by the replay.

- Both six-dimensional examples use $|z||G|^2 P\,\max(|c|+s) W$.
- The four-dimensional example uses $|z||G|^2[(V_1+(P-1)V_0)W+PC_0 W']$, with $V_0$ the ordinary radius maximum, $V_1$ the full radius maximum and $C_0$ the full $|c|$ maximum.

[WordMajorant](Virial/WordMajorant.lean) lets the replay round both turn weights upward. In the two coarse cases it can also replace both by their maximum and count a reversed seam. The next section evaluates the resulting bound.

**A finite alternative for the word sums.** [WordTruncation](Virial/WordTruncation.lean) proves that the mass row sum is $A$ and the phase row sum is at most $A$. Hence the depth-$k$ sum plus $A^k/(1-A)$ suffices. [ReturnOrigins](Virial/ReturnOrigins.lean) reduces this test to 12, 36 and 16 oriented departures respectively. This direct tail can be much looser than the half-walk bound. The accepted contour calculations still use the tighter return tables.

The [independent Python controls](../checks/first_return.py) check all block passages, both exceptional caps, and length-six first returns for all 64 oriented departures. They use direct simplex coordinates. They run in the verification workflow separately from the kernel proofs.

### Certified return tables and half-walk tail

[CertifiedReturns](Virial/CertifiedReturns.lean) proves a bound for every starting port and every truncation of the word sums. The theorems `four_words`, `lift_words` and `five_words` allow upper bounds $o,s$ for the two turn weights. [CertifiedDensity](Virial/CertifiedDensity.lean) substitutes them directly into the three density estimates. For the four-dimensional graph this is done twice, for mass and phase. The hypotheses include the simplex Gram equations where applicable, the reference equations, the upper half-plane condition, $A<1$ and $(k-1)\max(o,s)<1$ for each pair used. Here $k=2n$ counts center edges.

| Length | Degree 4, dimension 4 | Degree 4, dimension 6 | Degree 5, dimension 6 |
|---|---:|---:|---:|
| 2, 4 | 0 | 0 | 0 |
| 6 | 32 | 5 | 42 |
| 8 | 216 | 68 | 816 |
| 10 | 4,660 | 952 | 23,748 |
| 12 | 86,080 | 15,165 | 716,322 |
| 14 | 1,646,820 | 245,430 | 23,245,902 |
| 16 | 32,567,432 | 4,212,192 | Tail |
| Half length $h$ | 8 | 8 | 7 |
| $C_h$ | 319,256,382 | 34,302,222 | 231,881,912 |
| $C_h/k$ | 53,209,397 | 5,717,037 | 28,985,239 |
| Kernel checks | [TableFour](Virial/TableFour.lean) | [TableLift](Virial/TableLift.lean) | [TableFive](Virial/TableFive.lean) |

Each length row counts projected returns with one prescribed first color. The first column totals a vector of coefficients. Entry $t$ starting from zero multiplies $o^t s^{L-1-t}$ at length $L$. The last color must differ from the first. Both six-dimensional graphs allow a reversal at the seam and use $b=\max(o,s)$ at every turn. The [independent replay](../verify.py) compares each coefficient and $C_h$ with [integer-coordinate enumeration](../checks/walks.py).

**The finite comparison.** [Projection](Virial/Projection.lean) and [LiftMap](Virial/LiftMap.lean) send a chosen oriented edge to any specified label at the origin of a finite graph. The maps preserve half equality, all transitions and the equality of the two endpoints of a closed walk. The lift calculation retains its three phases. Reducing displacement modulo 3,563, 42,450 or 52,539 can create extra returns. [Transfer](Virial/Transfer.lean) proves the upper bound without requiring injectivity on vertices. The replay checks agreement with direct counts on the original graphs. The Lean guarantee there is an upper bound.

**Integer evaluation.** [PackedWalk](Virial/PackedWalk.lean) encodes each displacement in a cyclic array of base-$2^{40}$ digits, with 16 digits per displacement for the two-variable computation. [PackedDigits](Virial/PackedDigits.lean) and [Slots](Virial/Slots.lean) prove that every transfer adds the correct digits. The worst bounds $6^{15}$ and $8^{13}$ lie below the radix. [Decode](Virial/Decode.lean) connects the digits to the real weights. Integer targets are verified by `decide +kernel`.

**Infinite remainder.** [HalfKernel](Virial/HalfKernel.lean) proves symmetry by reversing oriented edges and proves the row sums by counting permitted continuations. The kernel argument counts turns, one less than the number of edges. [HalfJoin](Virial/HalfJoin.lean) identifies the count with a free middle junction at length $2h$ with the sum $C_h$ of squared endpoint multiplicities. At lengths $2h+2+2j$ it drops both junction restrictions. The middle kernel has row sum $k(k-1)^{2j+1}$. [WalkBounds](Virial/WalkBounds.lean) sums the comparison over all $k$ possible images of the fixed first color. This justifies division by $k$ even though the finite graph need not be edge transitive. [Estimate](Virial/Estimate.lean) combines the rows through $2h$ with a remaining contribution of at most

$$
C_h b^{2h-1}\frac{(k-1)b^2}{1-((k-1)b)^2}.
$$

**Rounded evaluation.** [ReturnRounding](Virial/ReturnRounding.lean) proves the least-integer property of ceiling division and bounds each row and the remainder after scaling. [FixedReturn](Virial/FixedReturn.lean) gives `four_scaled`, `lift_scaled` and `five_scaled`. For natural inputs $O,S,Q$ satisfying $(k-1)\max(O,S)<Q$, they require the applicable turn weights to be at most $O/Q,S/Q$. They return a word bound of `Fixed.total` divided by $Q$, including a separate upward rounding for each row and one for the tail. This matches the arithmetic of [returns](../checks/error.py), which uses $Q=10^{18}$. The Lean proof covers the mathematical evaluator. The following section supplies the turn inputs.

### Reference equations on parameter disks

[DiskCertificates](Virial/DiskCertificates.lean) supplies a solution of the reference equations and simultaneous enclosures on every stored **closed** disk. The entry points in `Virial.Grid` are `four_disks`, `lift_disks` and `five_disks`. They apply to any starting port and word depth. The two simplex theorems take the Gram identities. For each spectral parameter there is one model providing the equations, the estimates of $G,h,v_j$, the prefix bounds and the word bounds. In dimension four it supplies the mass and phase bounds at the same time.

| Graph | Boundary disks | Access disks | $A$ below | $(2n-1)\max(o,s)$ below |
|---|---:|---:|---:|---:|
| [Degree 4, dimension 4](Virial/DisksFour.lean) | 1,355 | 16 | 0.6900 | 0.7458 |
| [Degree 4, dimension 6](Virial/DisksLift.lean) | 711 | 19 | 0.7166 | 0.7829 |
| [Degree 5, dimension 6](Virial/DisksFive.lean) | 256 | 16 | 0.5923 | 0.6089 |

The displayed bounds round the integer ceilings upward. In the sharp case the corresponding phase ratio is below 0.6197. [SampleCode](Virial/SampleCode.lean) gives the exact uniform ceilings, in order $Z,A,P,o,s,o',s'$, in units of $10^{-18}$. Each word estimate uses the tighter values for its own disk. Bounds on different columns can be attained on different disks.

**Why a proposal suffices.** For a list of child species $L_i$, consider the finite map $F_z(x)_i=(z_i-\sum_{j\in L_i}x_j)^{-1}$. [HalfPlane](Virial/HalfPlane.lean) uses the normalized squared difference

$$
d(x,y)=\frac{|x-y|^2}{\Im(x)\Im(y)}
$$

for two inputs in the same open half-plane. Inversion preserves it. If the spectral inputs have $d<t$ and the child pairs have $d\le t$, the parent pair has $d<t$. For constant $z$ in the upper half-plane the map takes the product of the closed lower half-disks of radius $1/\Im z$ into itself and strictly below the real axis. [ForwardFixed](Virial/ForwardFixed.lean) minimizes the maximum component displacement on this compact image. A positive minimum would decrease after one application. This gives existence and uniqueness among lower-half-plane fixed points.

Let $c$ be the disk center, $r$ the radius and $\varepsilon=10^{-11}$. A proposed vector $v$ with negative imaginary parts is an exact solution with input $w_i=1/v_i+\sum_{j\in L_i}v_j$. If $|w_i-c|\le\varepsilon$ and $\Im c>r+2\varepsilon$, [ForwardDisk](Virial/ForwardDisk.lean) compares the two solutions and proves

$$
|x_i-v_i|\le\frac{(r+\varepsilon)(-\Im v_i)}{\Im c-r-2\varepsilon}
\qquad (|z-c|\le r).
$$

[ReferenceSystem](Virial/ReferenceSystem.lean) specializes the children to the root, bridge and internal levels. [GridProposal](Virial/GridProposal.lean) and [ReferenceCheck](Virial/ReferenceCheck.lean) prove that the cleared integer tests imply these hypotheses and that the rounded radii suffice. The floating-point iteration only proposes centers.

**Turn arithmetic.** [Grid](Virial/Grid.lean) and [GridProduct](Virial/GridProduct.lean) justify the integer square root, ceiling divisions and signed component floors. [TurnGrid](Virial/TurnGrid.lean) groups the odd and even path products with their exact multiplicities. For the phase it sums complex squares before taking a modulus. [TurnBounds](Virial/TurnBounds.lean) proves all seven bounds and strict convergence. [ReferenceWords](Virial/ReferenceWords.lean) applies the scaled return theorems to these very same weights.

**Coverage.** [ParameterCurve](Virial/ParameterCurve.lean) defines the four boundary pieces and a fifth piece for the vertical access segment up to imaginary part eight. Each has parameter $t\in[0,1]$. The quarter circle uses $(1+it)/(1-it)$ and its rotations. [ParameterMidpoint](Virial/ParameterMidpoint.lean) allows one rounding unit per coordinate. [ParameterTiles](Virial/ParameterTiles.lean) checks successive endpoints on a mesh of 32,768 intervals per piece, bounding variation over each entire subinterval by the speed times its half-width. [ParameterCover](Virial/ParameterCover.lean) proves that every parameter on each specified piece belongs to a certified disk. The final endpoint is included.

[The replay](../checks/reference.py) matches the ordered input disks and addresses, checks the residual by multiplication, and recomputes all seven scaled fields using per-exit counts. See the [verification guide](../docs/verification.md#reference-records) for regeneration.

### Density-image disks

For every stored parameter disk $D_a$ and every $z\in D_a$, [ImageLaw](Virial/ImageLaw.lean) proves that the spectral density $g_A(z)$ of the actual graph lies in a closed disk $B_a$. The three theorems in `Virial.Grid` are `four_image`, `lift_image` and `five_image`. They take the root law and, for the two simplex graphs, the Gram identities. Membership of the record and of $z$ in its disk supplies the other inputs.

**Local costs.** [CostShift](Virial/CostShift.lean) bounds $1/(2\Im z)$ between the floor at the top of $D_a$ and the ceiling at its bottom, in units of $1/Q$. Rounding the midpoint down and using the distance to the upper endpoint as radius contains the full interval. [CostLocal](Virial/CostLocal.lean) propagates this disk through the [two trial levels](#first-returns-and-turn-weights), summing the squared complex residuals before bounding their modulus.

[CostCases](Virial/CostCases.lean) separates the ordinary radius maximum $V_0$, the radius maximum $V_1$ allowing the two root exceptions, and the maximum center modulus $C$. With prefix bound $P$ and return bounds $W,W'$ for mass and phase, the rectangle uses

$$
\big(V_1+(P-1)V_0\big)W + PCW'.
$$

For the two circles the bound is $PBW$. On the boundary, $B$ maximizes the **sum** of center modulus and radius for each case. On the vertical segment both trial values become zero and $B$ bounds $|h|+(1+|h|^2)/\Im z$. The reference equations and all return weights stay fixed. [ImageBound](Virial/ImageBound.lean) proves that every multiplication rounds up, including the factor $|z|\,|G|^2$. The resulting error enlarges the radius of the disk for $1-zG$.

**Concrete data.** [ImageRecords](Virial/ImageRecords.lean) checks equality of the computed and stored lists in order. Each check decodes the center and the radius and rejects any unmatched row. [ImageTests](Virial/ImageTests.lean) proves the consequences of strict acceptance. [ImagePath](Virial/ImagePath.lean) applies the checks to every real parameter on the five pieces, including endpoints. The piece identity survives the cover proof, so the access exemption from clearance cannot apply to a boundary point.

| Graph | Original boundary + access | Modulus below on both | Boundary target | Distance above on boundary |
|---|---:|---:|---:|---:|
| [Degree 4, dimension 4](Virial/ImagesFour.lean) | 1,355 + 16 | 0.9932 | $0.3495+0.9000i$ | 0.0015 |
| [Degree 4, dimension 6](Virial/ImagesLift.lean) | 711 + 19 | 0.9700 | $0.3463+0.8914i$ | 0.0001 |
| [Degree 5, dimension 6](Virial/ImagesFive.lean) | 256 + 16 | 0.9400 | $0.1685+0.8977i$ | 0.0001 |

**Lift refinement.** Two of the original lift disks obstruct the stronger comparison with a rotated square at the stated target. [LiftRefinement](Virial/LiftRefinement.lean) keeps the original tables and replaces 53 boundary rows by two children each in a separate list. Lean checks the additional 106 images, the complete partition of 764 boundary and 19 access intervals, and the ordered estimates. The [displacement test](Virial/DirectionGrid.lean) uses the refined lift and original degree-five lists. The [midpoint check](../docs/analysis.md#5-directional-comparison-on-the-circles) provides a second calculation.

### Estimates used by the replay

[ReturnTail](Virial/ReturnTail.lean) proves a quadratic kernel bound and the summable geometric majorant for all omitted return lengths. The preceding construction discharges its hypotheses. [Bounds](Virial/Bounds.lean) proves the scalar flux inequality and exact sector and height cutoffs. [Disks](Virial/Disks.lean) proves the product error bound given center-rounding inequalities and the modulus and clearance consequences of disk acceptance.

## Scope of the formalization

The three sign theorems concern the specified periodic graphs. They leave open the first negative indices and relative frequencies of the signs. The fixed-size results cover all densities below one on growing period quotients. They leave close packing and convergence of the pressure on free boxes outside the graph-level statements.

The larger prescribed-neighborhood constructions and earlier first-negative indices are separate results in [the archive](../audit/README.md). They are outside this formalization.

## One-count spectral recovery

Start with [`Lift.universal`](Virial/RandomLiftCatalogue.lean) in the namespace `Virial.RandomMatching.Inverse`. For each known $d \ge 3$ the rule takes the part size $n$, the matching order $k$ and one exact count $M_k$. Its output is the adjacency characteristic polynomial of the hidden base. The error probability tends to zero for each fixed finite connected simple $d$-regular bipartite base when $k\to\infty$ and $k/n\to 0$.

A base with $s$ vertices per side admits $n=sN$. An ordinary $N$-lift samples a uniform permutation independently for each base edge. The theorem permits subsequences of admissible sizes. The same rule works for every fixed base of that degree. There is no claim of uniform convergence over growing bases, identification within a cospectral class, or efficient evaluation of the count or estimator.

| Proof step | Where to check it |
|---|---|
| Construct the sampling law and identify the independent fibre permutations | [Canonical lift](Virial/RandomLiftCanonical.lean) and [independence](Virial/RandomLiftIndependent.lean) |
| Derive nonbacktracking traces, multiplicities and the base polynomial | [Graph profiles](Virial/RandomBassGraph.lean) and the separate [Ihara–Bass identity](Virial/RandomBassCharpoly.lean) |
| Approximate a growing vector of even cycle counts by a Poisson product | [Window](Virial/RandomLiftWindow.lean), [trace comparison](Virial/RandomLiftFit.lean) and [lift law](Virial/RandomLiftRealize.lean) |
| Read short-cycle information from the count and compare candidate bases | [Decoder](Virial/RandomSingleDecoder.lean), [recovery](Virial/RandomSingleRecovery.lean) and [universal catalogue](Virial/RandomLiftCatalogue.lean) |

### Precision and the scope of testing

For adversarial relative error at most $2^{-B}$, [`Lift.precision_upper`](Virial/RandomLiftPrecision.lean) uses divergence of $B/\log_2(n/k)$ against each spectrally distinct competitor on common admissible sizes. [`Lift.precision_lower`](Virial/RandomLiftLower.lean) gives an allowed reporting rule that prevents simultaneous consistency for a pair on a common subsequence with bounded ratio.

### The noisy two-base test

[`Noise.threshold`](Virial/RandomNoiseTest.lean) in `Virial.RandomMatching.Inverse` compares two fixed bases of the same degree $d\ge 3$ with distinct adjacency characteristic polynomials. Fix $a\in[0,1]$. On any common admissible sequence tending to infinity, there exists $c>0$ such that for all $k\to\infty$ eventually satisfying $k\le c\log n$,

$$
\text{consistent tests based on } M_k
\quad\Longleftrightarrow\quad
\exists z\in\mathrm{changed},\quad a\sqrt{|z|}\ge\sqrt{d-1}.
$$

Here `Profile.changed` selects squared nonbacktracking roots with unequal multiplicities. The tests may depend on the two bases and the retention. Consistency means the sum of the two error probabilities tends to zero. The converse rules out consistency below threshold in this order range. The positive direction also holds at every growing sublinear order.

**Sampling.** [`Noise.experiment` and `Noise.sample`](Virial/RandomNoiseThreshold.lean) start from the canonical independent lift. A uniform subset of $\lfloor(1-a)dn\rfloor$ labelled left stubs specifies the deleted edges. [Uniform rematching](Virial/RandomNoiseSampling.lean) redraws the bijection on the exposed stubs, allowing the original partners. Condition on simplicity once, after averaging the entire experiment. This can change the probabilities of different exposures.

**Proof map.** [Yu, Theorem 3.6](https://arxiv.org/abs/2608.28539) gives prior work on logarithmic short-cycle approximation for noisy lifts. The Lean proof derives the needed bipartite case here. [`pool_identity`](Virial/RandomNoisePool.lean) gives a mixture of block matchings. [Mask concentration](Virial/RandomNoiseExposure.lean), [cycle mean comparison](Virial/RandomNoiseMean.lean) and [trace interpolation](Virial/RandomNoiseIdeal.lean) control the drift. [`forward_interior`](Virial/RandomNoiseInterior.lean) gives the joint Poisson window for $0<a<1$. The first coordinate counts pairs of parallel edges and has limiting Poisson parameter $(1-a^2)(d-1)^2/2$. [Conditioning](Virial/RandomNoiseCondition.lean) removes this coordinate. [Transfer](Virial/RandomNoiseWindow.lean) supplies both inputs to [`spectral_test_iff`](Virial/RandomSingleTesting.lean). [Endpoint arguments](Virial/RandomNoiseEnds.lean) cover full retention and complete deletion separately.

### Exact error and sublinear recovery

Let $P_n,Q_n$ be the two conditioned lift laws. A deterministic rule chooses the first base when $M_k\in A$. The [finite optimum](Virial/RandomNoiseRisk.lean) is attained over all $A\subseteq\mathbb R$,

$$
R_n(k)=\min_A\bigl[P_n(M_k\notin A)+Q_n(M_k\in A)\bigr].
$$

This is twice the error probability with equal prior weights. For base $H$, let $p_{H,m}$ denote the independent Poisson mass on cycle counts of lengths $2,4,\ldots,2m$ after conditioning. The first coordinate is identically zero. Write $q=d-1$ and let $B_H$ denote the nonbacktracking matrix. At length $2j$ for $j\ge2$, the [mean](Virial/RandomBassGraph.lean) is

$$
\mu_{H,j}=(1-a^{2j})\frac{q^{2j}}{2j}+
             a^{2j}\frac{\operatorname{tr}(B_H^{2j})}{4j}.
$$

For all pairs of fixed bases, including cospectral pairs, [Noise.optimal_error](Virial/RandomNoiseOptimal.lean) gives a constant $c>0$ such that, for every growing $k\le c\log n$ on common admissible sizes,

$$
R_n(k)\longrightarrow R_*=\inf_{m\ge0} R_m^{\rm cyc},
\qquad
R_m^{\rm cyc}=\sum_{v\in\mathbb N^m}
\min\{p_{F,m}(v),p_{G,m}(v)\}.
$$

The [prefix overlaps](Virial/RandomNoiseOverlap.lean) decrease weakly by projection. Their infimum is the exact value. The affinity supplies bounds on it. If $T$ bounds every finite partial sum of $(\sqrt{\mu_{F,j}}-\sqrt{\mu_{G,j}})^2$ over $j>m$, [Noise.truncation](Virial/RandomNoiseTruncation.lean) gives

$$
R_m^{\rm cyc}(1-\sqrt T)\le R_*\le R_m^{\rm cyc}.
$$

The stronger bound in [truncation_exp](Virial/RandomNoiseTruncation.lean) replaces $\sqrt T$ by $\sqrt{1-e^{-T}}$. This controls the error of cutting off the Poisson sequence. The convergence in graph size is a separate limit.

| Regime | Limit of the optimal sum in the logarithmic range |
|---|---|
| Complete deletion or identical adjacency characteristic polynomials | $1$ by [unit_iff](Virial/RandomNoiseRegimes.lean) |
| Distinct polynomials, positive retention, all changed roots strictly below cutoff | Strictly between $0$ and $1$ by [intermediate](Virial/RandomNoiseRegimes.lean) |
| A changed root at or above cutoff | $0$ by [zero_iff](Virial/RandomNoiseRegimes.lean) |

For **every** growing $k=o(n)$, [sublinear_error and sublinear_recovery](Virial/RandomNoiseSublinear.lean) give a particular one-count test with error sum tending to $R_*$. Consequently [the optimal sum](Virial/RandomNoiseOptimal.lean) is eventually below $R_*+\varepsilon$ for every $\varepsilon>0$, and converges to zero at and above the cutoff. This is a binary test for two specified noisy bases. The universal polynomial estimator above concerns ordinary lifts.

The rule decodes the [public depth](Virial/RandomSingleDepth.lean) and chooses the higher Poisson likelihood, breaking ties in favor of the first base. At positive retention the [decoded law](Virial/RandomNoiseDecode.lean) approximates the whole product on this prefix. Its proof needs local cycle structure only through twice the depth, which eventually fits in every positive logarithmic window. The [remainder estimate](Virial/RandomNoiseTail.lean) controls loop terms through the observed order $k$ by transferring image bounds through conditioning. The decoder takes no earlier matching counts as input.

The [lower bound](Virial/RandomNoiseRisk.lean) uses [reconstruction from cycles](Virial/RandomSingleConverse.lean) and needs the absence of exceptional supports through all of $k$, including odd $k$. This confines the optimality assertion below the cutoff to the small logarithmic range. Neither argument gives an impossibility theorem for observing the entire noisy graph.

## Finite random bipartite graphs

The results in `Virial.RandomMatching` address the simultaneous questions III.5 and IV.5 in [Federbush, *Four Amazing Positivities*](https://arxiv.org/abs/2105.10772v5). Their scope differs from the three infinite periodic graphs discussed above.

**Prior work.** [Emma Vine](https://doi.org/10.5281/zenodo.25579974), *Positivity of the differences of matching numbers in random regular graphs*, previously proved the simultaneous inequalities for fixed degree at least three. Her [Lean proof](https://github.com/emmavine/asymptotic-combinatorics/tree/8610a22750e626fe540f43208404cb6873ce92a4/matching-positivity/lean) covers labelled bipartite graphs, including the stronger virial inequality for $u_i-\log((n-i)!)$. The article also proves a weighted Poisson limit. We give a separate proof of the signs via uniform relative errors.

[**Joint theorem**](Virial/RandomPositivity.lean) `Virial.RandomMatching.federbush` assumes only $3 ≤ r$. Fix this degree and choose uniformly among simple regular bipartite graphs on two specified labelled sets of $n$ vertices each. With probability tending to one as $n$ tends to infinity, the sampled graph satisfies both families of inequalities simultaneously.

Let $m_i$ count size-$i$ matchings, and let $K_i$ be the corresponding count in the complete graph on $2n$ vertices. Put

$$
d_i=\log(m_i/r^i)-\log(K_i/(2n-1)^i),\qquad
u_i=-\log(i!\,m_i),\qquad \Delta f_i=f_{i+1}-f_i .
$$

All defined forward differences of $d$ are nonnegative, including order zero. For every $k ≥ 2$ and $i+k ≤ n$, the differences of both $d$ and $u$ are strictly positive. The second conclusion controls relative error simultaneously over this entire triangle, including $k=n$. The reference differences use the unconditional pairing mean in place of each matching count. The Lean reference sequences omit affine terms, which disappear at order two and above. For every positive tolerance, the fraction of graphs satisfying [both relative bounds](Virial/RandomComparison.lean) tends to one.

### Quantitative approximation by observed cycles

For $q=r-1$, let $m=\lfloor c\log n\rfloor$ with $0<c<1/\log q$. The [coefficient estimate](Virial/RandomLogCoupling.lean) `logarithmic_inventory` bounds the sum of absolute errors through order $m$ by $O_{\mathbb P}(m^4/n)$ when the logarithmic Newton coefficients are approximated by the transformed, centered circuit counts **of that same graph**. Length counts edges. The length-two count vanishes in a simple graph, while the centering still uses the unconditioned pairing model.

### From graph cycles to Poisson counts

The [prescribed-part coupling](Virial/RandomGraphPoisson.lean) `Inventory.graph_logarithmic_coupling` proves the same $O_{\mathbb P}(m^4/n)$ coefficient estimate with a vector of independent Poisson counts. For even lengths $4\le \ell\le m$ the means are $q^\ell/\ell$. All other counts are zero. At each sufficiently large $n$ the [joint table](Virial/RandomGraphTable.lean) has the exact graph and Poisson marginals. With probability tending to one, the whole vector agrees with the cycle counts of the sampled graph.

The [fixed-prefix result](Virial/RandomPrefixLaw.lean) recovers a consequence of Vine's process limit. For growing prefixes, [`Inventory.common_logarithmic_coupling`](Virial/RandomCommonCoupling.lean) takes one [infinite sequence](Virial/RandomPoissonStream.lean) of independent counts and realizes the graphs for all sufficiently large sizes on the same space. The [weighted comparison](Virial/RandomWeightedTransfer.lean) controls both the critical absolute sum through $m$ and the rescaled coefficients simultaneously. After multiplication by $\sqrt n$ the two discrepancies tend to zero in probability.

- The [pairing estimate](Virial/RandomFullCoupling.lean) bounds the error uniformly over count events by $O_r(m^9 q^m/n)$. The proof [forces a circuit](Virial/RandomScalarSwitch.lean), [bounds overlaps](Virial/RandomCircuitOverlapMean.lean) and [integrates a finite-event comparison](Virial/RandomFlowComparison.lean). Conditioning on simplicity gives the stated range of $c$.
- A separate [one-coordinate proof](Virial/RandomGrowingCounts.lean) works for $c<2/(3\log q)$, which suffices for the cubic case. For comparison, [Dumitriu and Zhu, Theorem 2.10](https://arxiv.org/pdf/2008.11760#page=12) use **half** the cycle length as their index. The [conversion](Virial/RandomHalfLengths.lean) takes a half-length estimate as a hypothesis. Neither of our two count proofs requires this input.

### Full maxima and the virial limit

Choose $1/\log r<c<1/\log q$. Then [one coupling](Virial/RandomCommonMaxima.lean) approximates both full maxima of relative errors by functions of the same Poisson sequence. The error is $o_{\mathbb P}(s_{n,r})$ for the graph maximum, where $s_{n,r}$ is the [lattice scale](Virial/RandomUniversalAsymptotic.lean), and $o_{\mathbb P}(1)$ for $n$ times the virial maximum. The [tail estimate](Virial/RandomUniversalBeyond.lean) accounts for all orders above $m$.

For the scaled virial maximum, [convergence of distribution functions](Virial/RandomVirialDistribution.lean) holds at each continuity point of the limiting law. Its distribution function is the decreasing limit of those of the finite Poisson maxima. The [point masses](Virial/RandomVirialLaw.lean) sum to one and the [support](Virial/RandomVirialSupport.lean) is unbounded above. The [maximum on the infinite sequence](Virial/RandomStreamMaximum.lean) is attained almost surely. Its [law](Virial/RandomStreamLimit.lean) is exactly this limit.

The [binomial formula](Virial/RandomBinomialProfile.lean) separates a centered linear term from the higher powers and the deterministic correction. The [variance of the normalized linear term](Virial/RandomLinearVariance.lean) tends to $(r-1)^{1/4}/(4\sqrt{\pi})$. The [proof](Virial/RandomVarianceScale.lean) computes the probability that two binomial counts agree, then uses the recurrence for consecutive masses to retain the even lengths. The [absolute series](Virial/RandomBinomialStream.lean) converges almost surely at every nonnegative weight below $\rho_r=r/(1+\sqrt{r-1})$. The [graph norm](Virial/RandomUniversalTail.lean) is bounded in probability at each such weight from one upwards through a positive fraction of the orders.

The comparison for the graph maximum still has an $n$-dependent target. A Gaussian limit for the signed amplitude, localization of the maximizing graph order and a joint limiting law with independence remain outside these theorems.

### Uniform second moments

Write $X_j$ for the [triangular coordinate](Virial/RandomCoordinates.lean) of the matching counts divided by their pairing means, with level shape normalized at $i=n$. For $n ≥ 4r$ and $1 ≤ j ≤ n$, the finite theorem [`simple_coord_second`](Virial/RandomSquare.lean) proves

$$
\mathbb{E}_{\mathrm{simple}} X_j^2
\le 4\exp(4+2r^2)\, j\left(\frac{2\sqrt{r-1}}r\right)^{2j}.
$$

The expectation is the arithmetic mean over labelled binary incidence matrices. Lean states the inequality after multiplying by their number. The zeroth coordinate equals one. The following steps give a direct proof for all levels, including $j=n$.

1. [Stub choices](Virial/RandomStub.lean) count completions of partial matchings with parallel edges distinguished. On simple pairings this count agrees with the graph matching count.
2. [Exchanging a point](Virial/RandomWalk.lean) in an $n$-set gives a three-term recurrence for intersection sizes. [The exchange operator](Virial/RandomExchange.lean) acts on level $j$ by the scalar $-j(rn-j+1)$.
3. [Pair transitivity](Virial/RandomOrbit.lean) makes the [permutation average](Virial/RandomRadial.lean) depend only on the overlap. [Radial uniqueness](Virial/RandomRecurrence.lean) and [normalization](Virial/RandomCovariance.lean) yield the [addition formula](Virial/RandomAddition.lean). [Summing it](Virial/RandomAggregate.lean) gives the covariance for arbitrary families of $n$-sets.
4. [Radial inversion](Virial/RandomInvert.lean) computes the multiplicity and the identity-pairing coordinate. The [coefficient shift](Virial/RandomShift.lean) uses positive factors and bounds finite weighted sums. The [pairing identity](Virial/RandomPairMoment.lean) gives an exact second moment, followed by geometric decay.
5. A [switching argument](Virial/RandomSwitch.lean) bounds the simplicity probability below by $\exp(-2r^2)$ for $n ≥ 4r$. [Transfer along equal fibres](Virial/RandomCondition.lean) gives the stated simple-graph bound.

### Logarithmic moments

The proof of [`logMoments`](Virial/RandomPositivity.lean) uses the same normalization $F(i)=m_i/M_i$ on the two probability spaces, where $M_i$ is the unconditional pairing mean. For each fixed $j$ and all sufficiently large $n$,

$$
(51/50)^j\,\mathbb{E}_{\mathrm{simple}}
\left|\binom nj\Delta^j\log F(0)\right|
\le 9e^{2r^2}(51/55)^j.
$$

The size threshold may depend on $r,j$. Summability lets the [block argument](Virial/RandomBlocks.lean) choose a finite cutoff before taking the limit. The joint theorem covers orders that grow with $n$.

1. [Loop identity](Virial/RandomLoopIdentity.lean). Average the product of two row scores over complete choices. Sets with a singleton row at either end have zero weight.
2. [Occupancy moments](Virial/RandomOccupMoment.lean). Bounded products are controlled by counting their union. At fixed size the expected number of eligible unions with a row of degree at least three tends to zero.
3. [Marked circuits](Virial/RandomPointTotal.lean). Mark an edge and remove the minimal eligible set containing it. An [exchange of two permutations](Virial/RandomRelabel.lean) gives a [finite disjoint-count estimate](Virial/RandomApartBound.lean). It yields the [centering](Virial/RandomCenter.lean) and [variance](Virial/RandomCircuitVariance.lean) without a distributional limit.
4. [Recovery](Virial/RandomRecoverBridge.lean). Invert the mean columns at each fixed index. The [Newton product](Virial/RandomGridProduct.lean) and [Taylor remainder](Virial/RandomGridTaylor.lean) justify passage to the logarithm.
5. [Cycle majorant](Virial/RandomLogCycles.lean). A binomial comparison gives $9(10/11)^j$ for the unweighted pairing coefficient. The [simplicity floor](Virial/RandomLogTransfer.lean) supplies the factor $e^{2r^2}$.

### What the library checks

- [Graph model](Virial/RandomAdjacency.lean) and [sampling law](Virial/RandomEnsemble.lean). Regular binary incidence matrices exist for $r ≤ n$. Hall's theorem gives positive matching counts at every size for positive degree. The two initial normalizations hold.
- [Stub pairings](Virial/RandomPairing.lean). Conditioning a uniform pairing on simplicity gives the uniform graph law. The proof counts all pairings over each graph.
- [Counting formulas](Virial/RandomCounts.lean), [baseline lower bounds](Virial/RandomBaseline.lean), [Newton bounds](Virial/RandomNewton.lean) and [uniform comparison](Virial/RandomUniform.lean). The estimates include $k=n$ and $i+k=n$.
- [Weighted products](Virial/RandomProduct.lean), [exponential and logarithm](Virial/RandomFunctions.lean), [exact truncation](Virial/RandomTail.lean) and [finite logarithm estimate](Virial/RandomLog.lean). The [block argument](Virial/RandomBlocks.lean) chooses a single norm bound before fixing a finite cutoff, then lets the graph size grow.
- [Level shapes](Virial/RandomLevels.lean), [entropy exponent](Virial/RandomExponent.lean) and [amplitude estimates](Virial/RandomAmplitude.lean) provide the deterministic estimates for the square bound.
- [The abstract matrix identity](Virial/RandomProjection.lean) is an alternative algebraic result. The graph proof uses the direct exchange calculation above.
- [The two-moment implication](Virial/RandomBound.lean) combines these estimates. The alternative [`simultaneous_of_tight`](Virial/RandomEnsemble.lean) accepts tightness of the logarithmic Newton norm directly.

The established mean formula is [Friedland, Krop and Markström, Lemma 4.5](https://arxiv.org/abs/0801.2256). The formal comparison uses its explicit expression. For the original finite-graph conventions see [graph positivity](https://arxiv.org/abs/1409.4549) and [virial positivity](https://arxiv.org/abs/1502.06734).
