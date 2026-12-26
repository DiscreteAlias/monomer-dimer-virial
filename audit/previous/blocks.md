# Independent check of the block-tree coefficients and complex obstruction

## Result and scope

Write \(D=n+1\), and replace each vertex of a \(2n\)-regular tree by \(K_{n,n}\) with one incident tree edge at each of its \(2n\) vertices. Assume a graph of maximum degree \(D\) has the same rooted balls through radius 180 at every vertex and the usual per-vertex pressure germ given by the local matching coefficients. This covers periodic lattices with finite approximations of negligible boundary. The proof only uses the matching-measure representation below and agreement through order 180 of the density series. It needs neither a global bipartition nor a prior perfect matching theorem.

For \(p(z)=2zP'(z)\), let \(M(p)=P(z(p))=\sum m_kp^k\) and \(A(p)=\sum_{k\ge2}a_kp^k\), where \(a_k=(1/k-m_k)/(k-1)\). The results are

| Degree | First negative \(m_k\) | First negative \(a_k\) | Strict upper bound on both radii |
|---|---|---|---|
| 4 | \(m_{83}\approx-0.0000689300274072\) | \(a_{55}\approx-0.0000168870051700\) | 0.95181 |
| 5 | \(m_{45}\approx-0.00293573229643\) | \(a_{25}\approx-0.0000895054668323\) | 0.91339 |

All earlier terms of each sequence are strictly positive in their indicated ranges. In both degrees both sequences have infinitely many strictly positive terms and infinitely many strictly negative terms. The bounds are one-sided. The proof does not identify the nearest singularity or assert a dominant asymptotic formula.

The self-contained checker **verify_blocks.py** runs with Python 3.10 or later. Run **python3 verify_blocks.py** in this directory. No input files or third-party packages are required. It prints exact fractions for the four first negatives. All tests use integer or rational arithmetic, and only the summary uses floating point. All finite decimal bounds below denote exact rationals.

## 1. Locality and normalization

For a finite graph \(H\) let \(Z_H(z)=\sum_j M_j(H)z^j\) count matchings by edges. The probability that \(v\) is vacant, as a rational function, satisfies
\[
R_v(H)=\frac{Z_{H-v}}{Z_H}
=\frac{1}{1+z\sum_{u\sim v} R_u(H-v)} .
\]
The coefficient through order \(j\) of the right hand side needs child ratios only through order \(j-1\). By induction its value is determined by the rooted radius-\(j\) ball, also when previously visited vertices are deleted along the recursion. The site average of \(1-R_v\) equals \(2z(\log Z_H)'/|V(H)|\). A boundary of vanishing relative size makes no contribution at any fixed order. Hence agreement of rooted balls transfers the density coefficients through that order, including the last one.

Use the Heilmann–Lieb theorem for the matching polynomial \(\mu_H(t)=t^{|V|}Z_H(-t^{-2})\). Its roots are real in \([-2\sqrt n,2\sqrt n]\). The uniform probability measure on the squares of all its roots, counted with multiplicity and including zeros, gives
\[
P(z)=\frac12\int_{[0,4n]}\log(1+yz)\,d\nu(y),\qquad
p(z)=\int_{[0,4n]}\frac{yz}{1+yz}\,d\nu(y)
\]
for the finite per-site pressure, and for any weak subsequential limit. This follows by pairing opposite nonzero roots. The finitely supported measures are probabilities on a compact interval, and the formulas pass to positive activities and analytic germs by continuity and uniform Taylor bounds. When all local coefficient limits exist, the moments determine the measure uniquely by polynomial approximation. In particular \(\int y\,d\nu=D\), so \(p'(0)=D\). These formulas continue analytically to the plane cut along \((-\infty,-1/(4n)]\).

There is also a local proof of the same representation if pressure is defined directly by the formal site-averaged coefficients. Truncate the rooted tree of simple paths from a site at depth \(m\), joining each path to its one-edge extensions. Write \(J\) for its adjacency matrix. Schur complementation at the root gives the same vacancy recursion for the diagonal entry of \((I-tJ)^{-1}\) when \(t^2=-z\). Its first \(m\) coefficients in \(z\) agree with the graph recursion since extending a simple path deletes all previously visited vertices. The root spectral measure of \(J\) is symmetric by tree parity. All eigenvalues lie in \([-2\sqrt n,2\sqrt n]\). Indeed orient each edge from parent to child and use \(2|ab|\le a^2/\sqrt n+\sqrt n\,b^2\) on the two endpoint values. Interior vertices have at most \(n\) children and the root has at most \(n+1\le 2n\), so the quadratic form is bounded in absolute value by \(2\sqrt n\) times the squared norm. Pairing the symmetric eigenvalues and pushing this probability measure forward by squaring gives the vacancy resolvent \(\int (1+yz)^{-1}\,d\nu_m(y)\). Taking a weak limit as \(m\to\infty\), then averaging sites, gives the same required representation of the density germ. This argument does not depend on the existence of finite quotients.

## 2. Computing the density and virial coefficients

In a branch of the block tree let \(h\) be the vacancy ratio at its root port when the bridge to its parent is removed. Finite truncations define a unique coefficientwise limit by the preceding recursion. All child branches have the same ratio by block symmetry. A vertex free of internal dimers can be vacant or use its own external bridge, with respective relative weights \(1\) and \(zh\). Set
\[
s=1+zh,\qquad x=z/s^2,\qquad v=1-1/s.
\]
Removing common child partition functions, a full block has weight \(s^{2n}F(x)\), with
\[
F(x)=\sum_{i=0}^n\binom ni^2 i! x^i,\qquad
G(x)=\sum_{i=0}^{n-1}\binom{n-1}i\binom ni i! x^i
=F(x)-xF'(x)/n,\qquad g=G/F.
\]
Here \(G\) enumerates internal matchings avoiding a specified vertex. In the cavity block the missing parent bridge reduces the weight to \(s^{2n}(F-vG)\), while vacancy of the port has weight \(s^{2n-1}G\). Thus
\[
h=\frac{g}{s(1-vg)},\qquad v=\frac{xg}{1-vg}.
\]
Writing \(B=vg\), the full-site vacancy probability \(q\) and the activity obey
\[
B=xg^2+B^2,\quad B(0)=0,\qquad
q=1-p=g-B,\qquad z=x(g/q)^2.
\]
This system fixes the origin branch without taking numerical square roots. If \(p_j=[z^j]p(z)\), Lagrange inversion with \(x=z\phi(x)\), \(\phi=(q/g)^2\), yields
\[
p_j=-\frac{1}{j}[x^{j-1}]q'(x)\phi(x)^j.
\]
The checker constructs \(B\) successively by convolution and verifies integrality at every division by \(j\). A second Lagrange inversion using \(P'=p/(2z)\) gives
\[
m_k=\frac{1}{2k}[z^{k-1}]\left(\frac{z}{p(z)}\right)^{k-1}.
\]
For integer computations let \(t=z/D\) and \(\psi(t)=D^2t/p(Dt)\). Then \(2kD^{2(k-1)}m_k=[t^{k-1}]\psi(t)^{k-1}\). In particular
\[
p_1=D,\quad p_2=-D(2D-1),\quad
m_1=\tfrac12,\quad m_2=\frac{2D-1}{4D},\quad
m_3=\frac{2D^2-1}{6D^2},\quad a_2=\frac1{4D},\quad a_3=\frac1{12D^2}.
\]
The checker verifies these normalizations and the strict signs up to each first negative. Conversely, the coefficients \(m_1,\ldots,m_N\) and \(D\) determine \(p_1,\ldots,p_N\), since \(z'(p)/z(p)=2M'(p)/p\) gives
\[
z(p)=\frac pD\exp\left(\sum_{k=2}^N\frac{2k}{k-1}m_k p^{k-1}\right)+O(p^{N+1}).
\]
Thus the finite-data hypothesis can equivalently be given using the virial coefficients or the corresponding entropy corrections with the known normalization.

## 3. Locating candidates and bounding the unknown tail

The block parameter also gives a way to discover suitable centers. Differentiate \(B(1-B)=xg^2\) and impose \(dp/dx=0\). Away from zero denominators this gives
\[
1-2B=R(x)=g^2/g'+2xg,\qquad R(x)^2+4xg^2-1=0.
\]
Candidate roots include \(x\approx-0.21584682+0.11754620i\) for \(D=4\) and \(x\approx-0.13639813+0.05388954i\) for \(D=5\). Recover \(B=(1-R)/2\), then \(z\) as above. The approximate \(z\) values are \(-0.18557239+0.02574128i\) and \(-0.11852741+0.01748553i\). These numbers merely suggest the test centers below. The proof does not rely on numerical roots, a choice of algebraic sheet, or exact agreement beyond order \(N\).

Use the conformal coordinate and transformed functions
\[
z=Z(w)=\frac{w}{n(1-w)^2},\quad
w=\frac{\sqrt{1+4nz}-1}{\sqrt{1+4nz}+1},\quad
f(w)=p(Z(w)),\quad V(w)=P(Z(w)).
\]
The unit disk maps into the cut plane. For \(u=1-y/(2n)\in[-1,1]\),
\[
\frac{yZ(w)}{1+yZ(w)}
=\frac{(y/n)w}{1-2uw+w^2}.
\]
Hence \(b_j=[w^j]f=\int(y/n)U_{j-1}(u)\,d\nu\), with \(U_{j-1}(\cos\theta)=\sin(j\theta)/\sin\theta\) understood by continuity. This quotient is a sum of \(j\) unit exponentials, so \(|b_j|\le4j\). In particular, the following bounds allow *every* continuation of the coefficient list subject to this inequality.

Let \(T(w)=\sum_{j=1}^N b_j w^j\). The integer coefficients used by the checker are
\[
S_j=n^j b_j=\sum_{i=1}^j\binom{j+i-1}{j-i}p_i n^{j-i}.
\]
For \(L=N+1\), \(d=0,1\) and \(|w|\le r\), the successive term ratios of the majorant \(4j^{1+d}r^{j-d}\) are bounded by \(r(1+1/L)^{1+d}<1\). Thus
\[
|f^{(d)}(w)-T^{(d)}(w)|\le
\frac{4L^{1+d}r^{L-d}}{1-r(1+1/L)^{1+d}}< E_d.
\]

## 4. Exact certificate and branch reachability

Use these centers \(c\), polynomial bounds \(U\), and density thresholds \(\rho\).

| \(D\) | \(c\) | \(U\) | \(\rho\) at \(N=180\) | \(\rho\) at \(N=150\) |
|---|---|---|---|---|
| 4 | \(0.10431531+0.87828538i\) | 0.951800 | 0.95181 | 0.95191 |
| 5 | \(-0.02730439+0.85876126i\) | 0.913381 | 0.91339 | 0.91350 |

The second row of parameters below is a stress test that discards the final 30 known coefficients. Here \(h\) denotes the radius of a disk, independent of the earlier cavity variable.

| \(N\) | \(r\) | \(h\) | \(E_0\) | \(E_1\) | \(\beta\) | \(\eta\) |
|---|---|---|---|---|---|---|
| 180 | 0.885 | 0.0001 | 0.000002 | 0.0004 | 0.001 | 0.005 |
| 150 | 0.887 | 0.002 | 0.000078 | 0.014 | 0.020 | 0.006 |

For both choices of \(D\) and \(N\) the checker proves by exact arithmetic
\[
|c|+h<r<1,\quad \Im c>h,\quad |T'(c)|<10^{-6},\quad
11<|T''(c)|<13,\qquad
\sum_{j=3}^N j(j-1)(j-2)|b_j|r^{j-3}<800.
\]
The final sum bounds \(|T'''|\) throughout the disk of radius \(r\). It also verifies the *continuous* segment bounds
\[
|T(ct)|<U,\quad |T'((1-h)ct)|>\beta,\qquad 0\le t\le1.
\]

For clarity, these segment tests use finite identities. Express \(T^{(d)}(at)\), for \(a=c\) or \(a=(1-h)c\), as \((X(t)+iY(t))/H\) with integer polynomials \(X,Y\) and a positive integer \(H\). If \(a=(A+iB)/s\), a common denominator is \(H=n^d(ns)^{N-d}\). The numerator at degree \(j-d\) is
\[
(j)_d S_j (ns)^{N-j}(A+iB)^{j-d}
\]
with falling factorials. Square the modulus and put \(\ell=2(N-d)\), \(X^2+Y^2=\sum_{k=0}^{\ell}C_k t^k\). The Bernstein coefficients of this squared modulus at degree \(\ell\) are
\[
\gamma_i=\frac{1}{H^2\ell!}\sum_{k=0}^i(i)_k(\ell-k)!\,C_k,\qquad 0\le i\le\ell.
\]
Indeed the coefficients of \(t^k\) in the degree-\(\ell\) Bernstein basis are \(\binom ik/\binom\ell k\), by the binomial theorem. The basis functions are nonnegative and sum to one on \([0,1]\). For \(d=0\) the maximum \(\gamma_i\) is below \(U^2\). For \(d=1\) the minimum exceeds \(\beta^2\). No sampling or rounding is used.

Set \(\epsilon=10^{-6}\). On the circle \(|w-c|=h\) the estimates imply
\[
|f'(w)-T''(c)(w-c)|
< E_1+\epsilon+400h^2<11h.
\]
Rouché's theorem gives exactly one zero \(w_*\) of \(f'\) in the disk, counted with multiplicity. This zero is simple. Also, throughout the closed disk,
\[
|f(w)-T(c)|<
\Delta=E_0+\epsilon h+\tfrac{13}{2}h^2+\tfrac{800}{6}h^3,
\qquad U+\Delta<\rho.
\]
For \(N=180\) the values \(T(c)\) are approximately \(0.34438636843+0.88731018116i\) and \(0.16850647971+0.89770203359i\). The bound \(\Delta<0.000002066\) localizes the actual critical values around the exact polynomial evaluations. Since \(\Im w_*>0\), the identity
\[
\Im Z(w)=\frac{(1-|w|^2)\Im w}{n|1-w|^4}
\]
and the integral representation give \(\Im f(w_*)>0\). In particular the critical value is nonzero. Conjugation supplies a second critical point and critical value.

Travel in the \(w\)-plane from zero to \((1-h)c\) along the radius. The path lies in \(|f|<U+E_0<\rho\), and \(|f'|>\beta-E_1>0\) along it. Its endpoint is strictly inside the disk, because \(h|c|<h\). Continue straight to \(w_*\). Throughout this second segment \(|f|<\rho\), and the derivative never vanishes until its endpoint by uniqueness in the disk. This explicitly reaches the critical point from the inverse germ at zero. A simple critical point gives a local quadratic map, hence a square-root obstruction to the inverse on this continuation.

If the Taylor radius of \(M\) were at least \(\rho\), then \(M(f(w))=V(w)\) near zero would extend by the identity theorem to the whole component of \(\{|w|<1,\ |f(w)|<\rho\}\) containing zero. This component contains \(w_*\) by the path above. But there the derivative of the left side is zero, whereas
\[
V'(w_*)=\frac{f(w_*)}{2}\frac{1+w_*}{w_*(1-w_*)}\ne0.
\]
This proves strict inequality for the Taylor radius and excludes cancellation by composing with the pressure. In particular it avoids inferring a bound from a critical value on an unverified sheet.

## 5. Positive real continuation and both signs

To check the positive branch without additional graph structure, set \(\theta=\arccos(1-y/(2n))\). The normalized Fejér kernel
\[
K(\theta)=\frac{\left|\sum_{j=0}^{N}e^{ij\theta}\right|^2}{(N+1)^2}
\]
is nonnegative and equals one at \(y=0\). Its integral is determined by the same finite data. Indeed,
\[
\frac{1+w}{1-w}(1-f(w))
=\int\frac{1-w^2}{1-2w\cos\theta+w^2}\,d\nu
=1+2\sum_{j\ge1}w^j\int\cos(j\theta)\,d\nu.
\]
Expanding the squared sum in \(K\) and substituting these coefficients gives
\[
\nu(\{0\})\le\int K\,d\nu
=1-\sum_{j=1}^N\left(1-\frac{j}{N+1}\right)^2 b_j<\eta.
\]
The final inequality is checked exactly. For \(N=180\) the integrals are about 0.004186731 and 0.004439671. Thus \(p(z)\) increases from zero to \(1-\nu(\{0\})>1-\eta>\rho\) on the positive real axis as \(z\) runs from zero to infinity. Its derivative \(\int y(1+yz)^{-2}\,d\nu\) is strictly positive at finite \(z\ge0\). The analytic inverse function theorem supplies analytic continuation of \(M\) along the positive real interval through \(\rho\).

The coefficient identity is
\[
M(p)=-\log(1-p)-p/2-pA'(p)+A(p).
\]
Since the radius \(R_M\) is below one, \(A\) has the same radius. Indeed subtracting the known analytic terms cannot change the radius below one, and multiplication of coefficients by \(k-1\) leaves the convergence radius unchanged. On the positive real axis the same identity determines \((A/p)'=(-\log(1-p)-p/2-M(p))/p^2\), so \(A\) also extends analytically through every positive point up to \(\rho\).

Finally a real series of finite positive radius \(R\) with eventually one sign is singular at the positive real point \(R\). To see this, subtract finitely many terms and multiply by a sign to obtain nonnegative coefficients. If the sum were analytic at \(R\), take derivatives from the left and use monotone convergence to obtain the derivative sums at \(R\). Its Taylor series centered at \(R\) would then converge at \(R+\delta\) for small \(\delta>0\). Interchanging the nonnegative sums and applying the binomial theorem would give convergence of the original series there, a contradiction. Applying this argument to \(M\) and \(A\) proves the assertions about both signs.
