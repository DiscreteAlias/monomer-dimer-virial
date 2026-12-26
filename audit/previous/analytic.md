# Independent calculation and strengthened margins

The original proof and the block review suffice for the requested result. This third route is included to expose shared normalization errors and to measure how much margin there is. The verification code is self-contained in verify.py.

Use the same $D=n+1$, $z(u)=u/[n(1-u)^2]$, $g(u)=p(z(u))$ and $u=nv$ as in the earlier record (the new variable $v$ is local to this note). Write $N$ for the order available. All bounds below are strict rational comparisons in the code unless a weak inequality is displayed.

## Independent series calculation

The root path recursion follows from partitioning matchings according to the status of one vertex. At each step only coefficients from an order lower are needed. Set $A=(1-nv)^2$. In variable $v$ a state with available children $j$ has series $R_i$ given by
$$
   R_i(A+v\sum_j R_j)=A .
$$
Include multiplicities. The root has one bridge and $n$ internal children. After entering by a bridge there are only $n$ internal children. At internal step $\ell$ in the current block the bridge is unused and there are $n-\lceil\ell/2\rceil$ internal children. The missing ports are counted in the opposite part only. The tree of blocks prevents any other previously visited block from intervening. Taking the complement of the root series gives $C(v)=g(nv)$ directly, avoiding a later series transform.

In this parametrization the pressure derivative is
$$
 \frac{d}{dv}{\cal P}(z(nv))=\frac{C(v)}{2v}\frac{1+nv}{1-nv}.
$$
Lagrange inversion at $C=0$ gives
$$
 2k m_k=[v^{k-1}]\,\frac{1+nv}{1-nv}\left(\frac v{C(v)}\right)^{k-1}.
$$
The checker multiplies series successively by the reciprocal $v/C(v)$. Its coefficient at order $j$ is scaled by $D^{j+1}$ to stay integral. The extracted diagonal is scaled by $D^{2(k-1)}$. The values reproduce the original fractions. The threshold for $a_k<0$ is $2km_k>2$. Testing the wrong threshold $1$ would answer a different question.

## Tail bound from angular moments

For each root, take the spectral measure of its self-avoiding path tree, square the spectral variable and write the result as $y=2n(1-\cos\theta)$. It is supported on $[0,4n]$ by the tree matching-root bound. The root probability of coverage is the average of $yz/(1+yz)$ with respect to this probability measure. This follows by taking the Schur complement of the root in $I-i\sqrt z A_T$ and pairing opposite eigenvalues. Finite trees truncated to increasing depth give the same conclusion in a local limit, since each moment eventually depends only on a finite ball and the measures have a common compact support. Root averaging, including conditioning on a prescribed local ball, therefore preserves the representation.

For the conditional mean over model roots set
$$
 H(u)=\frac{1+u}{1-u}(1-g(u))
 =\int\frac{1-u^2}{1-2u\cos\theta+u^2}\,d\nu
 =1+\sum_{j\ge1}h_j u^j,\qquad |h_j|\le 2.
$$
Here $g$ temporarily denotes that conditional mean and $h_j=2\int\cos(j\theta)d\nu$. The Fejér-kernel idea in the independent block review motivates using the same angular representation for the tail. If $P=\sum_{j=1}^N c_j u^j$ is its truncation then
$$
 g-P=-\frac{1-u}{1+u}\sum_{j>N}h_j u^j+
       (h_N-c_N)\frac{u^{N+1}}{1+u}.
$$
The boundary term must be kept. The checker ensures $|h_N-c_N|<3$ using $h_j=2-c_j-2\sum_{i<j}c_i$ (with $c_0=0$).

Use the radial segment from zero to $w$ followed by the whole disk of radius $\delta$ around $w$. The centers are $10^{-7}(1043153+8782854i)$ and $10^{-7}(-273044+8587613i)$ in degrees 4 and 5. On both sets $|u|\le r$, $\Re u\ge-.03$, with $r=.886,.861$, respectively. Hence $|1+u|\ge.97$, $|(1-u)/(1+u)|<1.1$ and its derivative has modulus below $2.2$. For $j=N+1$ put
$$
 T=2r^j/(1-r),\qquad T'=2jr^{j-1}/(1-r)+T/(1-r).
$$
Upper bounds on the value and derivative errors are
$$
 B_0=1.1T+3.1r^j,\qquad
 B_1=1.1T'+2.2T+3.1jr^{j-1}+3.3r^j .
$$

## A scalar test on the whole radial segment

Write $Q(t)=|P(tw)|^2=\sum_i Q_i t^i$ for real $t$. Polynomial division gives
$$
 Q(1)-Q(t)=(1-t)Q'(1)+(1-t)^2 A(t),\qquad
 A_j=-\sum_{i\ge j+2}(i-j-1)Q_i .
$$
Direct coefficient tests give $A_0+\sum_{j>0}\min(0,A_j)>4/5$. Completing the square shows
$$
 Q(t)\le Q(1)+5Q'(1)^2/16<h^2,\qquad 0\le t\le 1.
$$
This handles the tiny possible decrease at the end of the line. The following tests use powers of Gaussian integers and avoid numerical maximization. In all rows $|P'(w)|<3\cdot10^{-6}$, $|P''(w)|>11$, and the absolute coefficient sums on radius $r$ for derivatives one through three are below $8,60,800$.

| $D$ | $N$ | $\delta$ | maximum exceptional fraction $\epsilon$ | $h$ | radius strictly below |
|---:|---:|---:|---:|---:|---:|
| 4 | 180 | $10^{-6}$ | 0 | .951798996 | .95179901 |
| 5 | 180 | $10^{-6}$ | 0 | .913380192 | .913380193 |
| 4 | 108 | .001 | .00001 | .95181 | .952 |
| 5 | 88 | .001 | .00001 | .9134 | .914 |

## Exceptional roots, reachability and signs

Assume a local limit of finite $D$-regular graphs, with the model ball at all but a proportion $\epsilon$ of roots. No perfect matching is required for this extension. Each exceptional root still has the integral representation. For $z$ in the upper half-plane the functions $f=yz/(1+yz)$ and $1-f$ have modulus at most $|z|/\Im z$. This follows by minimizing $|1+yz|$ and $|1+1/(yz)|$ on their respective rays, including $y=0$ by continuity. On our segment and disk away from zero this upper bound is
$$
 \frac{|u|}{\Im u}\frac{|1-u|^2}{1-|u|^2}\le
 \frac{1.02(1+.06+r^2)}{1-r^2}<9 .
$$
On the disk $\Im u>.85$ and hence
$$
 \left|\frac{df}{du}\right|=
 \left|f(1-f)\frac{1+u}{u(1-u)}\right|<220.
$$
At zero the kernel vanishes. With $g$ now the mean over **all** roots, the two decisive inequalities for each row are
$$
 \max |g|\le h+3\cdot10^{-6}\delta+30\delta^2+B_0+10\epsilon<\rho ,
$$
$$
 \max_{|u-w|=\delta}|g'(u)-P''(w)(u-w)|
 \le3\cdot10^{-6}+400\delta^2+B_1+228\epsilon<11\delta .
$$
Here $P$ still uses the common good coefficients, and $\rho$ is the stated target. The first maximum is on the entire access set. We used $|P|<1$ there and $|P'|<8$ on the disk. The second inequality is Taylor's formula with a third-derivative bound. Rouché now gives a simple critical point inside. Its image is nonzero by positivity of the imaginary part of the density. If the pressure series in density had radius at least $\rho$, its composition with $g$ would agree with the activity pressure on the full component containing zero, including this point. The derivative of that composition vanishes there, while the activity pressure has derivative $g(u)(1+u)/(2u(1-u))\ne0$. Thus the upper bounds are strict. There is no assumption that this critical value gives the actual radius.

To reach the positive real endpoint apply the block reviewer's Fejér test with $M=64$. The conditional mass at $y=0$ is at most
$$
 \int M^{-2}|1+\cdots+e^{i(M-1)\theta}|^2\,d\nu
 =M^{-2}\sum_{j=0}^{M-1}(M-j)h_j<.017,\qquad h_0=1 .
$$
The exceptional roots can add at most $\epsilon$. The maximum reachable positive density therefore exceeds $\rho$, and the real derivative is strictly positive at every finite positive activity. Pringsheim applied separately to the positive and negative parts of the pressure coefficients gives equal reciprocal convergence radii. If just one part had the smaller radius, subtracting the part of larger radius would give continuation at the positive endpoint, contradicting Pringsheim. The entropy coefficients have the same two exponential rates by $m_k=1/k-(k-1)a_k$. The rate means the limsup of the $k$-th roots of the positive or negative parts, without a frequency claim. None of the exact first orders for the perfect model is asserted for arbitrary perturbed root laws.

