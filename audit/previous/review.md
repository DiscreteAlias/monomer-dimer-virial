# Referee report on the color-circulation placement

**Verdict.** The placement works for every base satisfying the stated hypotheses, including \(n=2\). Neither a girth threshold nor the Cayley property is needed for the distance or period arguments. The new placement has an exact interblock nonedge minimum of \(\sqrt{2+\chi}\), where \(\chi=2\sqrt{(n-1)/((n-1)N+1)}\). This tends to \(\sqrt2\) for large bases. The stronger interblock constants of the centered-star construction apply separately. A small modification below gives at least the golden ratio for every such base.

## Projection and the signed correction

Write \(d=2n\), \(m=nN\), \(b=m-N+1\). Then \(\ell^2=b/m>1/2\) by symmetry and trace. Write \(U\) for the isometry that repeats each color coordinate on its \(N/2\) matching edges and divides by \(\sqrt{N/2}\). Let \(M\) subtract the mean within each half and \(W=U\operatorname{im}M\subset V\). Set
\[
 \lambda=2\sqrt{(n-1)/(nN)},\qquad
 P_W=UMU^*=\lambda A,\qquad \chi=\lambda/\ell\le 2/3.
\]
Indeed \(A e=a_i\) on a black-to-white edge of color \(i\). Thus \(AP=PA=A\). The \(a_i\) have squared norm \(1/2\), distinct same-half product \(-1/(2(n-1))\), and opposite-half product zero.

For integral \(c\), if one half of the color totals \(x\) is nonconstant, at least \(n-1\) coordinate pairs differ. Consequently \(\sum_i(x_i-\bar x)^2=n^{-1}\sum_{i<j}(x_i-x_j)^2\ge(n-1)/n\) in that half. This gives \(\|Ac\|^2\ge1/2\) whenever \(Ac\ne0\). For sites \((z,j),(z',k)\), set \(c=z'-z\), \(B=2Ac+\sigma'a_k-\sigma a_j\). The endpoint term has norm at most \(\sqrt2\), so \(\langle Ac,B\rangle\ge0\), including when \(Ac=0\). The squared distance is
\[
 D^2=q(c)+\|B\|^2+2\chi\langle Ac,B\rangle,
 \qquad q(c)=\|Pc\|^2/\ell^2.
\]

For every pair of lifts, \(q(c)\ge t=\|c\|^2\). For example, \(H=I-P\) has \(He=\partial^*\phi_e\) with \(\phi_e\) harmonic off the endpoints of \(e\) and oscillation \(1-\ell^2\). Hence \(|(Hc)_e|=|\langle\phi_e,\partial c\rangle|\le1-\ell^2\). Use \(\|Hc\|^2=\langle c,Hc\rangle\) and \(\|c\|_1\le t\). This avoids any assumption on connected support. In fact \(q(c)>t\) for \(t\ge2\). A finite vertex-transitive graph has no cut vertex since leaves of a spanning tree are noncut vertices. The potential therefore has unique extrema by the strong maximum principle. Equality would require every supported edge to join the same two endpoints, impossible here.

## All distances

* For \(t=0\) the two simplices give \(K_{n,n}\), with same-half nonedge distance \(\sqrt{n/(n-1)}\).
* For \(t=1\), necessarily \(c=\sigma e_i\) for the step out of the first vertex. The matched case \(j=k=i\) gives \(B=0\). If just one label is wrong, say \(h\), put \(r=\|a_i-a_h\|^2\ge1\). Then \(D^2=1+(1+\chi)r\). If both are wrong, \(\langle Ac,B\rangle\ge1\) and \(\|B\|^2\ge2\). Thus the exact minimum among adjacent-block nonedges is \(2+\chi\) in squared units, attained with one opposite-half error.
* For \(t=2\), the two edges form a directed two-step path with distinct colors \(i,h\). Put \(v=a_i-a_h\), so \(Ac=\sigma v\) and \(B=\sigma(2v+a_k-a_j)\). The maximum and minimum of \(\langle v,a_r\rangle\) over all colors occur at \(i,h\), respectively, directly from the Gram matrix. Therefore \(\langle Ac,B\rangle\ge\|v\|^2\) and \(\|B\|\ge\|v\|\ge1\). Equality in both occurs at \(j=i,k=h\). Hence \(D^2>3+2\chi\).
* For \(t\ge3\), \(D^2\ge q(c)>t\ge3\). It would be incorrect to lower-bound \(\|B\|\) by one throughout this case. In a square block, take a reduced path of colors \(i,h,l\) with \(a_l=-a_i\perp a_h\), and both endpoint labels antipodal to \(h\). Then \(B=0\).

As \(\chi<1\), the exact minimum over all interblock nonedges follows. The global nonedge minimum is \(\sqrt{n/(n-1)}\), attained only within a single half of a block. The usual centroid identity shows optimality among realizations containing the induced block. The contact graph is bipartite by multiplying the base sign by the color-half sign.

## Periods and symmetries

The center map is \(TPz\), \(T=\ell^{-1}I_V+2A|_V\), a positive definite map on \(V\). Every admissible integral chain is a walk chain, by adding integral fundamental cycles using paths out and back. Consequently the center lift and contact graph are connected. Each base symmetry in the specified group acts by a signed permutation on chains, with global sign \(s\) given by the bipartition action. It commutes with \(P,A\), and sends \(a_i\) to \(s a_{\pi(i)}\). Add a chain from the root to its image to obtain an affine isometric lift. Site transitivity follows from arc transitivity and the translations \(T\Lambda\), with \(\Lambda=V\cap\mathbb Z^m\).

These are **all** translations. Internal bonds are precisely the unit edges lying in four-cycles. Each site has one external bond, and a four-cycle using external bonds would require two between the same two blocks, impossible. Hence every isometry preserves the block decomposition. The external directed vectors \(\pm Pe/\ell\) distinguish the base arcs, since for distinct edges \(e,f\)
\[
 |\langle Pe,Pf\rangle|=|\langle He,Hf\rangle|\le1-\ell^2<\ell^2.
\]
A translation preserves the directed external bond at a site and therefore preserves its base vertex and label. Its vector lies in \(T\Lambda\). There are exactly \(2nN\) sites per primitive cell. Any nonzero period has length at least \(\sqrt{\operatorname{girth}(Q)}/\ell\), since a nonzero integral circulation contains a simple cycle.

In fact any isometry acts on the period orbits of blocks and their bonds, giving a base automorphism. Its linear part maps the offsets from block centroids to the corresponding offsets. Since the base bipartition sign changes globally, and the \(a_i\) are distinct, the induced color permutation is independent of the vertex. Their Gram matrix recovers the unordered halves. Thus modulo periods the full isometry group is the full base automorphism group preserving the colors up to one global permutation respecting the unordered halves.

## Sharpness for nonadjacent blocks

For fixed \(n\) as girth tends to infinity, the minimum squared distance between nonadjacent blocks tends to \(3+2/(d-1)\). For a directed edge \(e\), the circulation \(Pe/\ell^2\) has flow one on \(e\) and total squared norm \(1/\ell^2<d/(d-2)\). If the girth is at least \(2r+2\), the two depth-\(r\) trees extending either side of \(e\) do not overlap. Orient their edges along continuations of the directed path. On either side, level \(s\) carries total flow one over \((d-1)^s\) edges. After subtracting the level means, the sum of squared deviations on both trees is at most
\[
 d/(d-2)-1-2\sum_{s=1}^r(d-1)^{-s}
 =2(d-1)^{-r}/(d-2).
\]
Thus for fixed-length directed paths of length \(t\), uniformly,
\[
 q(c)=t+2\sum_{s=1}^{t-1}(t-s)(d-1)^{-s}+o(1).
\]
For \(t=2\), use opposite halves and the extremal endpoint labels above. For \(t=3\), the chain must be a three-edge path and the displayed formula gives a strictly higher limiting lower bound. For \(t\ge4\), use \(q(c)\ge4\). This proves the limit. The constant \(\sqrt3\) is sharp uniformly in \(n\) when arbitrarily large girth is allowed, by then sending \(n\) to infinity.

## Optional strengthening by rescaling one subspace

For every \(u\in[\chi,1]\) use
\[
 X_u(z,j)=\frac{s}{\ell}(P-P_W)z+(2+u)Az+\sigma a_j,\qquad
 s^2=\frac{1-u^2/2}{1-\chi^2/2}.
\]
The original case is \(u=\chi\). Matched vectors remain unit. Expansion gives
\[
 D_u^2=s^2 q(c)+2(1-s^2)\|Ac\|^2+2u\langle Ac,B\rangle+\|B\|^2.
\]
All terms are nonnegative. The adjacent-block minimum squared is \(2+u\) by the same computation. For \(t=2\), the lower bound is \(3+2u\). The new center map and the map taking \(Pe\) to a matched vector are both positive definite on \(V\), so the period and symmetry proof still applies.

**One short uniform upgrade.** Take \(u=\max(\chi,(\sqrt5-1)/2)\). For odd \(t\), the two endpoints have opposite base signs, so the signed color totals sum to \(\pm1\). They cannot be constant within both halves. Thus \(\|Ac\|^2\ge1/2\). At \(t=3\), this gives \(D_u^2\ge1+2s^2\ge2+u\), using either \(s^2=1\) or \(u^2+u=1\). For \(t\ge4\), \(4s^2\ge4-2u^2>2+u\). The exact interblock nonedge minimum is \(\sqrt{2+u}\ge(1+\sqrt5)/2\). This exceeds \(\sqrt{5/2}\) even for square blocks.

**For \(n\ge3\) take \(u=1\)** to get an exact interblock minimum of \(\sqrt3\). Here \(s^2\ge1/2\). For \(t\ge6\) this suffices, and for \(t=5\) the odd bound gives \(1+4s^2\ge3\). For \(t=3,4\), one has \(\|Ac\|^2\ge1\), as verified below. This implies \(2\langle Ac,B\rangle\ge 2(2-\sqrt2)>1\), so \(D_1^2\ge3s^2+2(1-s^2)+1>3\).

* At \(t=3\) the signed color sum is, up to sign, \(a_i-a_h+a_l\), with \(i,l\ne h\). Its squared norm is at least \(3/2-1/(n-1)\ge1\).
* At \(t=4\), simplicity and bipartiteness force a trail of length four, possibly a four-cycle. A coefficient of magnitude two on a single edge violates the boundary condition. The color totals sum to zero and each half total has magnitude at most two. If both projections are nonzero their contributions add to at least one. If a half projection vanishes, its totals are constant, hence zero since \(n\ge3\). The other half then has zero sum and, if nonzero, a squared contribution at least \(n/(n-1)\). Both halves cannot vanish, since the third color of a reduced four-step trail cannot equal either negatively signed color, the second or fourth, after orienting the first step positively.

See the square supplement for a further modification attaining the same interblock minimum of \(\sqrt3\) for \(n=2\) and girth at least ten. None of these interblock constants claims optimality across all embeddings.
