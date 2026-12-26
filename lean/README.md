# Lean verification of monomer–dimer sign arguments

[Research audit](../docs/Lunars-Dimension-Audit.pdf) · [Main implications](Virial/Consequences.lean) · [Axiom check](Audit.lean) · [Computational replay](../docs/verification.md)

**Lean proves the infinite periodic geometry, path-tree spectral representation and thermodynamic pressure for all three graphs.** Both Euclidean placements of each graph give the same pressure. The sign conclusions still depend on the [remaining hypotheses](#what-remains-to-connect).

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

The three unconditional results in [Thermodynamics](Virial/Thermodynamics.lean) use the same graph and period maps as the geometry proofs. Each result covers both placements. For any root, **the same operator, probability measure and real virial series work for both placements**.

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

[SpectralConsequences](Virial/SpectralConsequences.lean) specializes the two sign implications below. The root law supplies the analytic functions, moment, spectral formula and derivative. The starting-point identity holds sufficiently far out, with no numerical threshold asserted here.

### From a contour to signs

The two main statements are in [Consequences](Virial/Consequences.lean).

- `Virial.Pressure.four_signs_of_contour` uses a finite sum of analytic zero orders at least two inside a bounded, convex, open set. The proof handles both two distinct preimages and a critical preimage.
- `Virial.Pressure.four_signs_of_circle` replaces that count with the reference density, scalar-product margin and error hypotheses used for the two circles in [the audit](../audit/lead/proof.md). A holomorphic quotient and the maximum modulus principle force a repeated fiber. This argument does not need a winding number as a hypothesis.

Both imply $R<\rho\le1$, where $R$ is the positive virial radius and $\rho$ the proposed cutoff. For each of $c=m,-m,a,-a$, they give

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
| [Consequences](Virial/Consequences.lean) | Equality of complex and real scalar radii, and assembly of the two implications |

### Estimates used by the replay

[ReturnTail](Virial/ReturnTail.lean) proves a quadratic kernel bound and the summable geometric majorant for all omitted return lengths. Its hypotheses include symmetry, the row count bound and the comparison obtained by dropping both joins. [Bounds](Virial/Bounds.lean) proves the scalar flux inequality and exact sector and height cutoffs. [Disks](Virial/Disks.lean) proves the product error bound given center-rounding inequalities and the modulus and clearance consequences of disk acceptance.

## What remains to connect

The following are proof obligations for an end-to-end result.

1. Connect the certified access paths to the proven neighborhood of infinity. Establish the positive-axis continuation and the entropy coefficient identity for the resulting real virial series.
2. Derive the first-return residual bound and turn weights for the actual graphs. Connect the finite return tables to the kernel hypotheses.
3. Check the finite enclosures in Lean. For the circles these must imply the scalar-product, error, peak and access bounds. The four-dimensional rectangle also requires a formal passage from its winding certificate to the analytic zero count.

The larger prescribed-neighborhood constructions and earlier first-negative indices are separate results in [the archive](../audit/README.md). They are outside this formalization.
