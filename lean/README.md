# Lean verification of monomer–dimer sign arguments

[Research audit](../docs/Lunars-Dimension-Audit.pdf) · [Main implications](Virial/Consequences.lean) · [Axiom check](Audit.lean) · [Computational replay](../docs/verification.md)

The project formalizes the geometry of an optimal unit block and the analytic steps that turn contour estimates into exponential subsequences of each sign. **The application to the three infinite periodic graphs is still conditional.** No Lean theorem here asserts that all the required inputs hold for any one of those graphs.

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

### Geometry

Let $n>1$. Each cross-part distance of a unit $K_{n,n}$ is one. If each same-part distance is at least $g\ge0$, then $g\le\sqrt{n/(n-1)}$. Equality forces a common centroid, two regular simplices of squared radius $1/2$, and orthogonal direction spaces.

| Module | Statements |
|---|---|
| [BlockGeometry](Virial/BlockGeometry.lean) | `global_bound`, `optimal_block`, `differences_orthogonal` and the interblock upper bound |
| [Dimension](Virial/Dimension.lean) | `dimension_bound` gives $2(n-1)$ as a lower bound for ambient dimension under equality. The $n=3,4$ corollaries give four and six. |
| [Examples](Virial/Examples.lean) | `k33_example` and `k44_example` construct single blocks attaining the two lower bounds with explicit coordinates. |
| [Radial](Virial/Radial.lean) | `optimal_interblock_rigidity` characterizes a unit external match meeting the local $\sqrt{2+\sqrt2}$ threshold by a radial direction. `radial_witness` constructs that one point. |

The local attainment theorems do not establish the periodic placement of all blocks at once. In particular, controlling unintended distances over all translates is a separate step.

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

1. Define each periodic point set and its contact graph in Lean, and prove all-translates separation, connectedness, bipartiteness, transitivity and full-rank periods.
2. Construct the thermodynamic pressure, path-tree measure and density. Prove analyticity, the spectral and derivative identities, the germ identity, positive radius, continuation on the positive axis and the entropy normalization for these graphs.
3. Derive the first-return residual bound and turn weights for the actual graphs. Connect the finite return tables to the kernel hypotheses.
4. Check the finite enclosures in Lean. For the circles these must imply the scalar-product, error, peak and access bounds. The four-dimensional rectangle also requires a formal passage from its winding certificate to the analytic zero count.

The larger prescribed-neighborhood constructions and earlier first-negative indices are separate results in [the archive](../audit/README.md). They are outside this formalization.
