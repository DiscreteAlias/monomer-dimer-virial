# Independent audit of the degree-four contour argument

**Verdict.** I found no proof-breaking issue under the stated hypotheses. I checked the comparison, the weighted walks and the transfer to pressure, and reproduced the certificate by an independent interval computation. With the same rectangle and the same target, both computations also certify the stricter bound **radius less than 0.9932**. The stronger claim requires the stricter settings described below. The original unmodified checker certifies the requested bound 0.995.

**Minor correction, applied in this archive.** The original checker rounds its summary to nearest before printing an inequality. In the reviewed version the access estimate is exactly 0.984076584563415, which exceeds the displayed upper estimate 0.984076584563. The proof compares exact integers to the threshold, so the proof is unaffected. Print all 15 digits by integer formatting or round upper bounds up and lower bounds down. Run both checkers without Python optimization.

## Reproduction

Use Python 3.9 or newer with the standard library. From this directory run

```
python3 -B blocks.py
python3 -B walks.py
python3 -B independent.py
python3 -B independent.py --strict
```

These programs do not import the original checker. The optional comparison program `compare.py` requires the reviewed sibling path `../dim26_analytic/verify4.py`. It compares each polynomial coefficient and reruns that checker with the archived `STRICT` switch enabled. It sets `RHO = 9932*I//10` and the minimum allowed margin to `3*I//2`.

| Computation | Contour segments | Upper bound for density modulus | Lower separation from target | Winding | Upper bound on finite access segment |
|---|---:|---:|---:|---:|---:|
| Original | 989 | 0.994910117404827 | 0.000500025420263 | 2 | 0.984076584563415 |
| Independent | 1111 | 0.994967522067920495552 | 0.000506684696540615793 | 2 | 0.990425851548362292587 |
| Original, stricter | 1805 | 0.993198609613985 | 0.001500451577886 | 2 | 0.984076584563415 |
| Independent, stricter | 1988 | 0.993198321034940753356 | 0.001500429398401805957 | 2 | 0.990425851548362292587 |

The four rows use the same contour and analytic inequality. Their numerical partitions and enclosures differ. Raw results are in `independent.log`, `strict.log`, `walks.log`, `blocks.log` and `compare.log`.

## Resolvent and phase audit

The path tree of a graph of maximum degree four embeds as a subtree of the infinite 4-regular tree. Directly, orient edges away from the root and bound each edge contribution by
\(2|u v|\le |u|^2/\sqrt 3+\sqrt 3 |v|^2\), with \(u\) nearer the root. The coefficient at each vertex is at most \(2\sqrt3\). Bipartiteness of the tree symmetrizes the spectral measure, and its pushforward by squaring has support in \([0,12]\) and first moment four. This verifies the spectral range even if no geometry is used.

In the tree of blocks, once a bridge is traversed, a simple site path cannot reverse that bridge in its next center step. Such reversal would reuse the arrival port or the previous site. Since the covered center graph is a tree, every subsequently reached block is fresh. The internal forward branching numbers are \(2,2,1,1,0\) after respectively one to five internal steps. The fresh-block recursion is therefore the one in the certificate. There is just one lower-half-plane solution. The holomorphic self-map has bounded image and a second interior fixed point would force it to be the identity.

Cutting at the first projected center repetition gives a common rooted subtree. At most one child is cut per retained parent, since each port has one external edge. Two retained parents can be ancestors of one another, yet the first omitted branches are disjoint in the site path tree. Overlap of projected sites across branches is immaterial. The residual has disjoint sets consisting of the parent, its first omitted child if present, the child's children and their children. At the parent the normalized residual is \(h-\alpha\), or \(h\) if missing. The other entries are \(\lambda\alpha-1-k\beta\), \(\lambda\beta-\alpha\), and \(-\beta\). The multiplicities are one, \(k\), and \(t\). All sums converge by square summability and bounded branching.

The sign in the complex bilinear identity follows from \(R_Xr=F-R_Xe_0\) and \(e_0^TF=G_T\). In particular,
\[
G_X-G_T=-F^Tr-\frac{i}{2\eta}r^Tr+
r^T\left(R_X+\frac{i}{2\eta}\right)r .
\]
The last term has modulus at most \(\|r\|^2/(2\eta)\), since the scalar resolvent on the real line lies on a circle centered at \(-i/(2\eta)\). No conjugation belongs in the first two terms. Replacing \(t\) by an upper bound changes the complex coefficient by \(i(T-t)\beta^2/(2\eta)\). Its absolute size is paid exactly by the increased norm bound. This replacement must precede the grouping of complex coefficients.

The program `blocks.py` enumerates all simple internal paths from all possible arrivals, including the exceptional case of immediate departure at the root. Reentry on a previously unused port has at most two internal continuations after an ordinary visit. Each such continuation has at most two of its own continuations, including its external edge. When only the initial port was used the two possible pairs of maxima are \((2,6)\) and \((3,6)\). A previously used reentry port means a missing child.

For the complex sum fix the prefix including the first departure port and fix the whole label word of the first-return suffix. In all its intermediate blocks, the only restriction on internal choices is a simple site path from arrival to the indicated exit. Projected centers and their distinctness depend only on the word. The original visit to the repeated block is fixed. Hence the child classification, \(k\), and the substituted bound on \(t\) are constant for the whole product of choices. Summing before taking the modulus yields the paired weights, with exactly \(L-1\) factors of \(h^2\). Only after this grouping may the prefix and first-return conditions be dropped. The per-exit multiplicities \(1,3,4,6,4\) were also independently enumerated. The unrestricted departure mass in root units is \((1+Z)\sum_{j\ge0}A^j\). Its exceptional part is exactly one. This checks both the phase cancellation and the coefficient \(V_1+(P-1)V_0\).

## Independent return calculation

Represent labels by \((1,0),(0,1),(-1,-1)\) in each of two separate coordinate planes. An alternating count of total sum zero maps to the origin precisely when its entries are constant on each half and opposite across halves. Thus this coordinate test is equivalent to the required quotient test on even words. The first label can be fixed by the symmetries of the two halves.

The forward dynamic program in `walks.py` tracks the last label and endpoint, weighting opposite-half transitions by a formal variable. Each polynomial is encoded in base \(2^{40}\), larger than the total number \(5^{15}\) of possible length-16 nonbacktracking words with first label fixed. Consequently no carries mix counts. A backward reachability filter for the last eight steps allows all reversals. It excludes only states that cannot end at the origin. Last labels different from the first impose the cyclic condition. The counts are \(0,0,32,216,4660,86080,1646820,32567432\). Every coefficient agrees with the original pairing algorithm.

Let \(D_j\) here denote the scalar count of length-\(j\) returns, all first labels allowed, with nonbacktracking required except at the closing seam. To count two length-eight walks with a common endpoint, concatenate the first with the reversed second and cancel the maximum inverse run at the junction. For a nonempty reduced walk and \(r\ge1\) canceled pairs, the first inserted edge must avoid the two adjacent labels, leaving four choices. The rest have five choices each. A completely canceled pair has \(6\cdot5^7\) possibilities. This gives independently
\[
C=D_{16}+\sum_{r=1}^7 4\cdot5^{r-1}D_{16-2r}+6\cdot5^7=319256382.
\]
For longer words, dropping the two joins with the outer length-eight pieces is valid for an upper bound. The middle nonbacktracking kernel has norm at most its constant row sum by symmetry and Cauchy–Schwarz. The unrestricted comparison quotient is symmetric on the six labels, so division by six for a fixed initial label is legitimate. Its length-18 term is bounded by \(5Cb^{17}\), followed by a geometric ratio \(25b^2\). The latter is tested below one.

## Independent interval method

The second checker uses real and imaginary intervals with denominator \(10^{21}\). Each real product or quotient rounds its lower endpoint down and its upper endpoint up. In place of a fixed point disk for whole parameter segments, it proves the branch at the midpoint and transports diagonal resolvents by a spectral inequality.

At the midpoint write \(d=\lambda-h\). Eliminating the five internal fractions gives
\[
d-3a_1=\frac{M(d)}{N(d)},\quad M(d)=d^6-9d^4+18d^2-6,\quad N(d)=d^5-6d^3+6d.
\]
The roots of \(N\) are real, so the denominator is nonzero for lower-half-plane \(h\). The cavity equation is equivalent there to \(hM(d)+(h^2-1)N(d)=0\). A numerical iteration only proposes a center. The polynomial is translated to that center and scaled exactly over Gaussian integers. On radius \(10^{-10}\), the lower bound for the modulus of the linear term exceeds the sum of upper bounds for every other term. Rouché gives a solution in this lower-half-plane disk, hence the unique physical solution. The midpoint values of \(h,a_j,G_T\) follow with interval arithmetic.

For any diagonal resolvent \(m\) of a real self-adjoint operator given by a positive spectral measure, and \(|\lambda-\lambda_0|\le\delta<\eta_0=\Im\lambda_0\),
\[
|m(\lambda)-m(\lambda_0)|
\le\frac{\delta}{\eta_0-\delta}\big(-\Im m(\lambda_0)\big).
\]
Indeed \(|\lambda-s|\ge(1-\delta/\eta_0)|\lambda_0-s|\) for real \(s\). Integrate the scalar difference. Each of the forward and root diagonal resolvents has such a measure. Enlarging their rectangles by this bound covers the whole segment. The checker builds the residual entries explicitly, sums their costs, and checks both target separation and the density bound.

Every accepted rectangle for \(g_T-p_*\) avoids zero, and consecutive rectangles contain a common image endpoint. Select the lower left corner of each consecutive intersection as a polygon vertex. The image arc and corresponding chord lie in the same convex rectangle, hence admit a homotopy avoiding zero. The signed crossing count of the positive imaginary ray is two. This differs from the original checker's disk-center polygon and positive real ray. In the original computation the bound on consecutive centers gives a valid homotopy as well.

## Transfer and scope

On the specified contour the estimates give Rouché's strict inequality and a strict modulus bound. The interior modulus bound follows by the maximum principle. The upper access ray has \(\Re \lambda^2<0\) and \(\Im \lambda^2>11\), and the tail bound \(12/\sqrt{265}\) is below either threshold. The germ identity \(M(g_X)=V_X\) thus continues from infinity if the density-pressure series radius is at least the threshold, including equality. Here \(M\) denotes pressure as a function of density, unrelated to the polynomial above. On the convex rectangle
\[
\Im(g_X/\lambda)=\int \frac{y\eta(3x^2-\eta^2-y)}{|\lambda(y-\lambda^2)|^2}\,d\nu(y)>0.
\]
Therefore \(V'_X=-g_X/\lambda\) has negative imaginary part throughout, and so does every segment average. Distinct preimages violate injectivity, and a repeated zero violates the chain rule. This argument proves a strict upper bound without proving anything about the closest singularity's location or type.

For the usual entropy correction \(A(p)\) after removing the degree-four mean-field terms, differentiating the Legendre identity gives
\[
A''(p)=\frac{1}{1-p}-\frac{M'(p)-1/2}{p}.
\]
Equivalently \([p^n]M=1/n-(n-1)[p^n]A\) for \(n\ge2\). Hence the radii coincide below one. The positive-axis step for periodic graphs uses tori retaining the disjoint perfect matchings inside the blocks. The pressure satisfies \(P(z)\ge\tfrac12\log z\) for \(z\ge1\). Since \(P(z)=\tfrac12\int\log(1+zy)\,d\nu(y)\), division by \(\log z\) and passage to infinity exclude any atom at zero. The density \(p(z)=\int zy/(1+zy)\,d\nu\) then rises to one and has positive derivative at every positive finite \(z\). The inverse and both series germs continue analytically along the positive density interval below one. Pringsheim's theorem applied to either sign after subtracting finitely many coefficients rules out either eventual weak sign for both series.

In the dimension-four example the two independent triangular relations and vanishing total count give exactly the required alternating relation. The lattice, inversion and half permutations act transitively as required, and the internal perfect matchings survive passage to large translation tori. For a dimension-five dipole lift with zero alternating label count on every closed walk, the same bound follows directly by inclusion of return sets. This audit concerns the analytic implication for graphs meeting the stated hypotheses. It does not establish a dimension lower bound, audit an independent geometric embedding in dimension five, or extend the sign conclusion to graphs without the stated pressure and positive-axis input.
