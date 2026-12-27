# Additional enclosure of the three density contours

This calculation reuses the graph constructions, contours and first-return estimate of the [audit](Lunars-Dimension-Audit.pdf), pp. 3–10. It combines explicit half-walk counts, a residual test for the reference Green functions and an adaptive disk cover of the **actual** density image. This is a second implementation of a shared mathematical argument. It cannot detect every possible error in the common argument.

Run `python3 -B verify.py --new` to reproduce it. The Python modules under [checks](../checks/) use the standard library. Only the regression comparison reads the older return polynomials. The reference checks also compare the parameter disks with the committed Lean records. The enclosures themselves come from newly enumerated counts.

## 1. Counting suffixes of a first return

Each center has one incident edge of each of $2n$ colors. Record an integer per color, adding one on a step from black and subtracting one from white. The half sums of the simplex vertices vanish. On a fixed side two color records describe the same unlifted center precisely when their difference is an integral multiple of $(1,\ldots,1,-1,\ldots,-1)$. Set the first component to zero by using this relation. In the six-dimensional triangle lift retain the two integer coordinates of the third complex coordinate as well. The extra increment uses the phase at the black endpoint even on a backward step.

[walks.py](../checks/walks.py) counts walks with no immediate reversal up to depth $h$. For each endpoint it retains the last color, whether the first color was zero, and, in the four-dimensional case, the number of turns switching halves. The total at depth $m$ must equal $2n(2n-1)^{m-1}$.

A closed walk of length $2m$ starting with color zero is uniquely a left half and a reversed right half with the same endpoint. The left half starts with zero. The two last colors must differ at the join. Only for the sharper four-dimensional count do we also require different first colors, since a true first return cannot reverse at the seam. When recording switches between halves, add the two half counts plus the switch at the join. This counts exactly $2m-1$ turns. The first specified edge costs no turn.

The code checks the length-six count by enumerating words and testing the unnormalized relations directly. It compares every four-dimensional polynomial coefficient with the [archived polynomial log](../audit/dim26_secondopinion/walks.log). For the two six-dimensional cases, summing the joined halves gives the same counts as the [archived endpoint recurrence](../audit/lead/returns.py).

For lengths beyond $2h$ the proof uses the sum $C_h$ of squared endpoint multiplicities at depth $h$. It drops the two join constraints on either side of a middle walk of even length $2j>0$. The middle counting operator has norm at most its common row sum $k(k-1)^{2j-1}$, where $k=2n$. Divide the total by $k$ by symmetry of the first edge. With $b$ the larger nonnegative turn weight the upper bound is

$$
\frac{C_h}{k-1} b^{2h-1}
\frac{((k-1)b)^2}{1-((k-1)b)^2}.
$$

Convergence is checked separately on every accepted disk.

## 2. Reference tree on a parameter disk

[disks.py](../checks/disks.py) uses integer units of $10^{-18}$. After a complex multiplication the two center components are floored and the disk radius includes two units for rounding. All nonnegative upper bounds round outwards. Real lengths use the integer square root. The inputs to every acceptance comparison are integers.

The approximation loop proposes values $v$ for each forward resolvent type, including the root. The proof starts only after rounding these proposals to rational points. For a parameter disk centered at $\lambda_0$ of radius $d$, with $\eta_0=\Im\lambda_0$, put $\epsilon=10^{-11}$. The program checks $\Im v<0$ and

$$
|D_v|<\epsilon,\qquad D_v=1/v+\sum_{\rm children}v_{\rm child}-\lambda_0
$$

by clearing denominators. Give the forward tree a vector $f$ beginning at $v$ and multiplying by the child proposals along the path. The identity

$$
-\Im v=|v|^2\left(\eta_0+\Im D_v+\sum_{\rm children}(-\Im v_{\rm child})\right)
$$

summed through finite depths, with the nonnegative boundary term discarded, gives $\|f\|^2\le(-\Im v)/(\eta_0-\epsilon)$. Also $(\lambda_0 I-A+\operatorname{diag}D)f=e_0$. For $\lambda$ in the disk, $r=(\lambda I-A)f-e_0$ has norm at most $(d+\epsilon)\|f\|$. The symmetric bilinear resolvent identity and $\|(\lambda I-A)^{-1}\|\le1/(\eta_0-d)$ yield

$$
|G_{\rm true}-v|\le
(d+\epsilon)\left(1+\frac{d+\epsilon}{\eta_0-d}\right)
\frac{-\Im v}{\eta_0-\epsilon}
\le\frac{(d+\epsilon)(-\Im v)}{\eta_0-d-2\epsilon}.
$$

Thus a false floating-point proposal cannot pass on the strength of convergence of its numerical iteration. The integer residual test supplies the inclusion.

The [Lean proof](../lean/README.md#reference-equations-on-parameter-disks) gives an alternative derivation of this same radius. It proves existence and uniqueness of the lower-half-plane solution of the finite reference system and controls its change under separate perturbations of the spectral input at each species. The integer test is verified on every stored parameter disk.

## 3. Transferring to the actual graph

[error.py](../checks/error.py) applies the first-return formula from the audit, pp. 7–9. The boundary parent is the path just before an external edge would first revisit a center. Every possible omitted child contributes a residual. If the child is present, let $k'$ and $t$ be its child and grandchild counts. Replacing $t$ by an upper bound in both the complex term and the nonnegative term is valid by the triangle inequality. For the six-dimensional graphs we use $t\le nk'$.

For degree four in four dimensions use the [sharper grouped estimate](../audit/dim26_analytic/certificate.md). An ordinary earlier passage used sites of both halves, so $k'\le 2$ and $t\le 2k'$. An immediate first departure from the root also allows $(k',t_{\max})=(2,6),(3,6)$. Missing children are included. Given the prefix and the return colors, all intermediate centers are fresh. The replacement for $t$ makes the complex residual coefficient independent of the internal paths in those intermediate blocks. Sum those paths **before** taking the modulus of each grouped term. The two turn weights for this sum can therefore be smaller than the weights used for the nonnegative part. This grouping is confined to complete first-return groups. Discarding the prefix constraints only happens after taking absolute values.

The resulting number $E$ is an upper bound on the density difference, including the factor $|\lambda|$. Add it to the radius of the disk enclosing $1-\lambda G_T$ to enclose the image under $g_X$.

The [Lean disk theorems](../lean/README.md#density-image-disks) check every term of this calculation with scale $Q=10^{18}$. The two coarse access paths use the zero trial in place of the boundary trial. [A second calculation](../checks/images.py) reads the coefficient rows from the Lean sources and recomputes the costs, rational sums and image triples. Both implementations share the proposals and the mathematical decomposition.

## 4. Direct winding and access

[contours.py](../checks/contours.py) covers the same counterclockwise rectangle and circles as page 10. For a circular quadrant the parametrization $(1-t^2+2it)/(1+t^2)$ on $[0,1]$ has speed at most two. The covering disk includes the maximum displacement from the parameter midpoint and two rounding units. Every accepted image disk is strictly inside the required modulus bound. Boundary disks also avoid the target with positive clearance.

To justify the polygon winding, deform each image subarc inside its disk into the two segments joining its endpoints through the disk center. Successive disks contain the common image endpoint. Their center-to-center segment lies in their union, which is star-shaped about that endpoint. Hence the two segments through the endpoint can be replaced by the direct segment without crossing the target. The checker tests consecutive disk intersection, including the closing pair, and counts signed positive-ray crossings with half-open endpoint conventions. It verifies winding two for the actual density in all three cases.

The vertical access path from the top of each contour is checked up to imaginary part eight. Beyond it, the root spectral support gives $|g_X|\le 2\sqrt n/8$. The lower bound on $3(\Re\lambda)^2-(\Im\lambda)^2$ throughout each convex contour interior ensures pressure injectivity as in the audit. The analytic contradiction and the positive-axis argument are mathematical steps. Their validity does not follow from a successful program exit alone.


## 5. Directional comparison on the circles

The [circle theorem](../lean/Virial/Circle.lean) needs a stronger condition than avoiding the target. Write $c$ for the **image** disk center, $r$ for its radius, $p$ for the target and $u$ for the unit radial vector in the **parameter** plane. A sufficient condition at a nonzero direction $\gamma$ is

$$
\Re\big((c-p)\overline{\gamma u^2}\big)>r|\gamma|.
$$

Indeed the scalar product changes by at most $r|\gamma|$ when $c$ is replaced by any point of the image disk. The disk modulus test already supplies the other strict inequality.

**An obstruction on the original lift cover.** Consider the intervals $[11/64,12/64]$ on piece zero and $[47/64,48/64]$ on piece one. Let $d_j=(c_j-p)\overline{u_j^2}$ at their parameter midpoints. The [integer check](../checks/circle_margin.py) proves

$$
|d_0+d_1| \le 0.010354881796274417 < 0.013459864193795443 = r_0+r_1.
$$

Adding the two desired strict inequalities and applying Cauchy–Schwarz would give the opposite strict inequality. Thus the original two disks cannot both certify this comparison at $p=0.3463+0.8914i$ for any common direction. This is a limitation of the enclosures. Both still pass the winding test.

**A sufficient arc test.** On a parameter interval of width $1/m$, the arc speed bound gives $|u-u_*|\le 1/m$ relative to its midpoint $u_*$. Both vectors have modulus one, so $|u^2-u_*^2|\le 2/m$. The checker obtains a lower bound for

$$
\frac{\Re((c-p)\overline{\gamma u_*^2})}{|\gamma|}
-r-\frac{2|c-p|}{m}.
$$

For interval index $k$, set $b=2m$, $a=2k+1$ and $t_*=a/b$. Before rotation, the unit direction is $(b^2-a^2+2abi)/(b^2+a^2)$. The checker squares this rational complex value and multiplies by $(-1)^j$ for quadrant $j$. For a positive projection, rounding the denominator and the norm in the last term upwards and the quotient downwards gives a lower bound. The test rejects a nonpositive projection immediately.

| Graph | Direction | Original arcs | Bisected | Final arcs | Lower bound over final arcs |
|---|---|---:|---:|---:|---:|
| Degree 4, dimension 6 | $1+2i$ | 711 | 53 | 764 | 0.000005617868304087 |
| Degree 5, dimension 6 | $i$ | 256 | 0 | 256 | 0.001708690650488436 |

All selected parents pass after one bisection into two children. The original 19 lift access intervals stay in place. The [separate lift data](../lean/Virial/LiftChildren.lean) and [refinement proof](../lean/Virial/LiftRefinement.lean) certify the new parameter cover and the ordered image disks in Lean. The midpoint calculation is a Python check. Lean uses the same final arcs and proves a second estimate directly in the parameter plane.

**Displacement on a certified disk.** Write $a$ for the parameter center and $b=0.06$. Put $z=a+bu$ and $V(z)=\gamma(z-a)^2$. For $|u|=1$ we have $V(z)=(\gamma b^2)u^2$ and $|V(z)|=|\gamma|b^2$. The positive factor $b^2$ preserves the comparison. The Lean field `factor` represents the direction $\gamma$ in this section and `Comparison.gamma` represents $\gamma b^2$. [DirectionGrid](../lean/Virial/DirectionGrid.lean) encloses $(c-p)\overline{V(z)}$ in a disk of center $w$ and radius $s$ using the whole parameter disk. For any density value $g(z)$ in the certified image disk,

$$
\Re\big((g(z)-p)\overline{V(z)}\big)
\ge \Re w-s-r|\gamma|b^2.
$$

[DirectionBound](../lean/Virial/DirectionBound.lean) proves this estimate with outward rounding. The term multiplying $r$ uses the sharp modulus on the circle, even when the parameter enclosure extends beyond it. [DirectionTables](../lean/Virial/DirectionTables.lean) checks strict lower bounds in the last column with kernel reduction. The middle column reports the minimum computed by the [integer replay](../checks/circle_margin.py) on the same rows. These quantities use the scale of $V$ and differ from the unit-normalized midpoint clearances above.

| Graph in dimension six | Minimum computed lower bound | Strict reserve in Lean |
|---|---:|---:|
| Degree 4 | 0.000000042450188943 | 0.00000004 |
| Degree 5 | 0.000006142124640828 | 0.000006 |

[CircleDirections](../lean/Virial/CircleDirections.lean) covers every unit direction, including quadrant endpoints, by using $t=\Im u/(1+\Re u)$ after rotation into the first quadrant. The certified partition then supplies the domain and image for each point. [The analytic application](../lean/Virial/CircleCriterion.lean) uses $T(u)=g(a+bu)$ and $E(u)=0$ because the projection and modulus estimates already include all image error. This proves the [two six-dimensional sign theorems](../lean/README.md#six-dimensional-sign-theorems) without a winding-number computation in Lean.

## 6. Rectangle winding and zero count

[The Lean argument](../lean/README.md#four-dimensional-sign-theorem) measures the change of a continuous logarithm of the density difference $w=g(z)-(0.3495+0.9i)$. It applies directly to the boundary image of the analytic function. The polygon test in Section 4 is a separate calculation with the same image disks.

**Cuts.** For a translated image disk of center $x+iy$ and radius $r$, choose $s=1$ for $\log w$ and $s=-1$ for $\log(-w)$. The latter needs an additive constant to be a logarithm of $w$. The distance from the rotated center to the negative real ray equals

$$
\sqrt{\max(sx,0)^2+y^2}.
$$

The integer [replay](../checks/contours.py) rounds this down, then subtracts $r$. The minimum lower bound over the required branches is $0.000407614502077571$. In Lean the equivalent strict test requires $x^2+y^2>r^2$ and either $sx>0$ or $|y|>r$. Both closed pieces adjoining each midpoint must pass.

| Switch along the positive traversal | Branch sign before and after | Signed imaginary part bounded below | Replay lower bound |
|---|---|---|---:|
| Southwest corner | $+1$ to $-1$ | $\Im w$ | 0.004328168043305141 |
| Bottom midpoint | $-1$ to $+1$ | $-\Im w$ | 0.002893389747854106 |
| Right midpoint | $+1$ to $-1$ | $\Im w$ | 0.000462716429007348 |
| Northwest corner | $-1$ to $+1$ | $-\Im w$ | 0.002796218620862995 |

The southwest and northwest signs use the first bottom and last top disk respectively. The numeric lower bounds here come from the replay. Lean checks the strict signs. Summing the argument increments on the six pieces gives $4\pi$. The polygon calculation gives winding two and reversing its orientation gives minus two.

**Analytic count.** [RectangleCount](../lean/Virial/RectangleCount.lean) proves the order sum equals the winding. The compact rectangle and nonzero boundary give finiteness of the zero set by analyticity. Removing $(z-a)^k$ at an interior zero of order $k$ subtracts $k$ turns. A nonzero continuous function on the filled rectangle admits a continuous logarithm by the covering property of the exponential, so the remaining factor contributes zero. [RectangleDensity](../lean/Virial/RectangleDensity.lean) gives exactly two zeros with multiplicity. The result allows a double zero and makes no assertion that the two preimages are distinct.
