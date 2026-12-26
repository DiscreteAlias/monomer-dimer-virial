# Square supplement for girth at least ten

This is an optional stronger construction. For \(n=2\), simply taking \(u=1\) in the rescaled placement fails to give interblock distances at least \(\sqrt3\) for all large-girth bases. On the three-step example with \(B=0\), the squared distance tends to \((41/9)/2+1/2=25/9<3\). The following modification repairs that case.

## A separate coefficient on the half difference

Put \(\tau_i=\pm1\) according to the color half, \(Cz=\sum_e \tau_{i(e)}z_e\), and \(h=(\tau_{i(e)})_e/\sqrt{2N}\). This is a unit circulation perpendicular to \(W\). Let \(P_h\) project onto its line. Use
\[
 X(z,j)=\frac{s}{\ell}(P-P_W-P_h)z+3Az+\frac{Cz}{\sqrt{10}}h+\sigma a_j,
 \qquad s^2=\frac{2/5}{1-3/(N+1)}.
\]
Every base symmetry under consideration preserves the line of \(h\), even when it negates \(h\). Both linear maps on \(V\), giving the center position and the matched vector, are positive definite. This retains the symmetry and exact translation arguments. Write \(\epsilon=s^2/(N+1)\le1/15\), so \(s^2=2/5+3\epsilon\). Orthogonal decomposition gives
\[
 D^2=s^2 q(c)+(1-4\epsilon)\|Ac\|^2+
 (1/10-\epsilon)(Cc)^2+2\langle Ac,B\rangle+\|B\|^2 .
\]
The coefficients are nonnegative. For \(t=1\) the first three terms sum to one. The minimum squared separation of adjacent-block nonedges is therefore exactly three. At \(t=2\), the last two terms alone give at least three.

## A three-step estimate

For a directed three-edge path \(e,f,g\), write \(p_{ef}=\langle Pe,Pf\rangle/\ell^2\), etc. Apply the two-tree bound from the report with \(d=r=4\), giving a total squared error at most \(1/81\). Rooting it on \(f\), the two level-one values at \(e,g\) sum to at least \(2/3-\sqrt2/9\). Rooting it on \(e\) gives \(p_{eg}\ge1/9-1/9=0\). Hence
\[
 q(e+f+g)\ge3+2(2/3-\sqrt2/9)>4.
\]
The girth guarantees every chain of integral squared norm \(t<10\) with the required boundary is a simple path if nonzero. The normalized projection energy along a simple path is superadditive for consecutive subpaths. Indeed the cut component of a first subpath is a gradient whose potential has its maximum at the junction, so its product with the second subpath is nonpositive. The subpaths themselves have disjoint support. Thus \(q(c)\ge t+\lfloor t/3\rfloor\) for \(t<10\).

## Remaining chains

* At \(t=3\), if both outer colors are in the half opposite the middle color then \((Cc)^2=9\) and \(\|Ac\|^2\ge1/2\). Thus \(D^2\ge4s^2+(1-4\epsilon)/2+9(1/10-\epsilon)=3+\epsilon\). Otherwise an outer color is antipodal to the middle color, so \(\|Ac\|^2\ge2\) and \(4s^2+2(1-4\epsilon)>3\).
* At \(t=4\), if \(Ac\ne0\) then \(\|Ac\|^2\ge1\). Indeed the two half totals have equal parity. If both are odd each contributes at least \(1/2\), while if both are even a nonzero contribution is at least two. Thus \(D^2\ge5s^2+1-4\epsilon\ge3\). If \(Ac=0\), the two halves have constant integer counts. They cannot all vanish since color three differs from colors two and four. Hence \(|Cc|=4\), giving \(D^2\ge5s^2+16(1/10-\epsilon)=18/5-\epsilon>3\).
* At \(t=5\), \(\|Ac\|^2\ge1/2\) and \(|Cc|\ge1\) by parity, giving \(D^2\ge6s^2+(1-4\epsilon)/2+1/10-\epsilon=3+15\epsilon\).
* At \(t=6,7\), use \(q(c)\ge8\), and at \(t\ge8\) use \(q(c)\ge t\). Then \(D^2\ge8s^2>3\).

Together with the \(n\ge3\) rescaling, this gives exact interblock minimum \(\sqrt3\) for every \(n\ge2\) in a common large-girth family, without changing the dimension or the integral lift.
