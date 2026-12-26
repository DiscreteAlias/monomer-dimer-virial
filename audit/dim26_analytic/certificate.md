# A degree-four certificate in dimensions four and five

Run `python3 verify4.py` with assertions enabled. The checker uses integer inequalities, apart from a floating-point proposal that is proved correct by a separate disk test. All decimals in the bounds below denote rationals.

## Scope and transfer to other dimensions

Use a 6-regular simple bipartite center graph. Each edge has one shared label in $\{0,1,2,3,4,5\}$ at its endpoints and each vertex sees every label once. Labels form halves $\{0,1,2\}$ and $\{3,4,5\}$. Replace each center by $K_{3,3}$ with its six labeled vertices, connecting like-labeled ports by the center edges. Assume the decorated graph is transitive, with pressure given by the local matching coefficients. The proof works as well for an average of roots satisfying the same hypotheses on their center graphs.

For a center walk record its **alternating count**, the sum of successive label unit vectors with signs $+,-,+,-,\ldots$. Require each closed walk to have alternating count a multiple of $e=(1,1,1,-1,-1,-1)$. This holds for the dimension-four minimum-dimension example, because its only label relations are the two zero half-sums and the count has total sum zero. It also holds for the dimension-five dipole lift and every abelian lift with global edge coloring whose signed edge counts vanish on closed walks. The proof uses no further information about their center returns.

## Resolvents and the comparison tree

For $\lambda=x+i\eta$, $\eta>0$, let $z=-1/\lambda^2$. Write $X$ for the rooted tree of finite simple site paths in the decorated graph, adjacent by extending one step. Let $T$ be the same path tree at a chosen lift of its root after the centers are replaced by their universal covering tree. Use adjacency $A_Y$, resolvent $R_Y=(\lambda-A_Y)^{-1}$, root diagonal $G_Y$, and root density $g_Y=1-\lambda G_Y$ for $Y=X,T$. The operators are bounded self-adjoint by bounded degree. The vacancy recursion identifies $g_X$ with the density germ, which continues to the upper half-plane by
$$
 g_X(\lambda)=\int_{[0,12]}\frac{y}{y-\lambda^2}\,d\nu(y),\qquad
 V_X'(\lambda)=-g_X(\lambda)/\lambda,
$$
where $V_X$ is the pressure in this coordinate, and $\int y\,d\nu=4$. These are the path-tree spectral formulas in the earlier block proof.

The diagonal resolvents of forward subtrees after crossing a bridge, and after taking $j=1,\ldots,5$ internal steps within the fresh block, are $h,a_j$ respectively. Schur complementation gives
$$
 a_6=0,\quad a_j=\frac1{\lambda-h-(3-\lceil j/2\rceil)a_{j+1}},\qquad
 h=\frac1{\lambda-3a_1},\qquad
 G_T=\frac{h}{1-h^2}.
$$
The $a_j$ descending recursion followed by the $h$ equation is a holomorphic self-map of the open lower half-plane with image bounded by $1/\eta$. Thus it has at most one fixed point there, by Schwarz's lemma after mapping a fixed point to zero. The forward resolvent supplies such a point. The checker's direct disk-inclusion test also ensures existence by the fixed point theorem for closed disks, so it selects the correct branch. Along any simple path the vector $f=R_T e_0$ starts at $G_T$ and multiplies by the corresponding forward resolvents at successive children.

## Cutting and improving the residual

Track centers along the path, recording only bridge crossings. A simple path in $T$ cannot immediately reverse a bridge in that record, because this requires using its arrival port again. Its center projection in the actual graph is therefore nonbacktracking. Retain the rooted subtree obtained by omitting a bridge and all its descendants whenever the bridge would be the **first** repeat of any projected center. The retained vertices are identical in $X$ and $T$. Internal continuations at those vertices only see the current block's own simple path. Each omitted bridge has a distinct retained parent $u$, with model child value $h f_u$. In $X$ that child may be missing because the arrival port has already been used. The omitted subtrees for different parents are disjoint in the path tree, including when their parents are comparable.

Set $F=f$ on the retained vertices in $X$. If the actual child exists, assign it $\alpha f_u$ and assign each of its $k$ children $\beta f_u$, where
$$
 \alpha=.42-.10i,\qquad \beta=.10-.05i.
$$
Set all other entries to zero. This gives an $\ell^2$ vector because each distinct retained parent contributes boundedly many new entries. For $r=(\lambda-A_X)F-e_0$, transpose denotes the complex bilinear pairing. The symmetry $R_X^T=R_X$ gives
$$
 G_X-G_T=-F^T r+r^T R_Xr,\qquad
 \left\|R_X+\frac i{2\eta}I\right\|\le\frac1{2\eta}.
$$
Indeed $R_Xr=F-R_Xe_0$ and $F_0=G_T$. For real spectral variable $s$, $|(\lambda-s)^{-1}+i/(2\eta)|=1/(2\eta)$. Thus the error in $G$ is bounded by
$$
 \left|\sum_u c_u f_u^2\right|+\sum_u v_u |f_u|^2 .
$$
The coefficients for a missing child are $c=h+ih^2/(2\eta)$ and $v=|h|^2/(2\eta)$. For an existing child with $k$ children of its own and $t$ grandchildren set
$$
 d=h-\alpha,\quad b=\lambda\alpha-1-k\beta,\quad w=\lambda\beta-\alpha .
$$
These are the residuals divided by $f_u$ at the parent, child and each of its $k$ children. At each grandchild the normalized residual is $-\beta$. Consequently
$$
 c=d+\alpha b+k\beta w+\frac{i}{2\eta}(d^2+b^2+kw^2+t\beta^2),
 \qquad
 v=\frac{|d|^2+|b|^2+k|w|^2+t|\beta|^2}{2\eta}.
$$
We may replace $t$ by any upper bound $T_u$ in **both** quantities. The possible loss when replacing $c$ in the modulus is at most $(T_u-t)|\beta|^2|f_u|^2/(2\eta)$, exactly paid by the increase in $v$. This step makes $c$ independent of other visited centers.

In the block being revisited, let $r_0$ be the number of previously used ports on the side of the new arrival and $r_1$ on the opposite side. Then $k=3-r_1$, and $t\le k(3-r_0)$, since each child can use at most $2-r_0$ other ports on the arrival side and its own bridge. Whenever the original passage through that block included an internal step, $r_0,r_1\ge1$. The only exception is an immediate departure via the root bridge at the very start of the path, since a later arrival must make an internal step before passing to a different bridge. Thus use the following cases, as well as the missing-child case.
* The ordinary cases $(k,T_u)=(0,0),(1,2),(2,4)$ have maximum $v$ denoted by $V_0$, including the missing-child case.
* Add $(2,6),(3,6)$ for the exceptional departure. Denote the maximum $v$ over all cases by $V_1$ and the maximum $|c|$ over all cases by $C_0$.

## The cancellation and the return polynomial

For $j=1,\ldots,5$ write $p_j=\prod_{l=1}^j a_l$. Counts of internal simple paths of length $j$ to **one fixed exit** are
$1,3,4,6,4$ respectively, alternating between opposite and same halves. In total they are $3,6,12,12,12$. Define
$$
 O=|p_1|^2+4|p_3|^2+4|p_5|^2,\quad
 S=3|p_2|^2+6|p_4|^2,\quad
 Z=3O+2S,\quad
 o=|h|^2O,\quad s=|h|^2S,\quad
 A=3o+2s,\quad P=\frac{1+Z}{1-A}.
$$
Use also the paired weights
$$
 o'=|h^2(p_1^2+4p_3^2+4p_5^2)|,\qquad
 s'=|h^2(3p_2^2+6p_4^2)|.
$$

For each retained boundary parent, decompose the projected center path including its prospective return into a prefix and the closed suffix from the first visit of the center to be revisited. Write $L$ for the suffix length in bridges. The vertices of the suffix are distinct before the closing step, so its first and last labels differ. If they agreed, the last center before closure would be the center just after the suffix began, impossible by distinctness and nonbacktracking. A simple center graph excludes $L=1,2$. The suffix is cyclically nonbacktracking. Its $L-1$ turns **excluding the seam** are counted by opposite or same half of their consecutive labels.

Fix all choices through the first departure of the suffix, ending at its source port. Fix also the suffix label sequence. The intermediate $L-1$ blocks are fresh and distinct, so their choices of internal paths are independent; all of them give the same parent classification after the replacement of $t$. The factor multiplying $|f|^2$ at the source port in the sum of $|f_u|^2$ is the product of $o,s$ at those turns. There are exactly $L-1$ bridge factors, because the final bridge is cut. For the complex sum $\sum c_u f_u^2$, first add over **all** these intermediate internal paths, then take the modulus. This gives the product of $o',s'$ instead. The needed absolute summability follows from the distinct parents in the $\ell^2$ vector. These groups may be bounded separately before discarding the prefix and first-return restrictions, so no cancellation is assumed over discarded groups.

Let $W(o,s)$ bound the sum of these products over possible suffixes with one fixed first label, uniformly in the start vertex. Ignoring previous centers increases this nonnegative sum. The analogous sum for the paired weights is $W(o',s')$. In units of $|G_T|^2$, all first departure weights sum to at most $P$. Indeed a prefix of zero bridges gives $1+Z$, and with $j\ge1$ prefix bridges it gives at most $(1+Z)|h|^2 A^{j-1}Z=(1+Z)A^j$. The exceptional departure accounts for exactly one unit before summing suffixes. Combining gives the bound tested by the checker,
$$
 |g_X-g_T|\le E=|\lambda| |G_T|^2
 \left[(V_1+(P-1)V_0)W(o,s)+P C_0 W(o',s')\right].
$$

## Counting the allowed words

A return label word obeying the alternating-count hypothesis closes in the graph whose states are integral count vectors modulo $\mathbb Z e$ and whose steps alternately add or subtract a label vector. The sum of coordinates determines the side. Normalize by subtracting the first coordinate times $e$. Every permitted original return has a unique word, so it suffices to count words in this state graph. Label permutations preserving the unordered halves act transitively on labels. The word test and half comparisons are also unchanged by reversing the initial sign.

For even length $2j$ through 16 the checker counts all cyclically nonbacktracking closed words with first label zero. It extends two nonbacktracking walks from the same start to a common midpoint, the first with initial label zero and the second with initial label distinct from zero. Require their last labels to differ. Reversing the second gives precisely a valid cyclically nonbacktracking word, with the desired number of opposite turns the sum in both halves plus the join at the midpoint. If $Q_{j,t}$ counts words with $t$ opposite turns, the totals for $j=1$ through $8$ are $0,0,32,216,4660,86080,1646820,32567432$.

Let $D_j$ be the symmetric kernel counting nonbacktracking walks of length $j$ on the state graph. Its row sums are $6\cdot 5^{j-1}$ for $j\ge1$, hence so is the upper bound on its $\ell^2$ norm by Cauchy–Schwarz. The endpoint table gives $C=\|D_8 e_{\rm root}\|^2=319256382$. For $j>8$, ignoring both joins in pieces of lengths $8,2(j-8),8$ and allowing all first labels bounds the total count by $C\,6\cdot 5^{2(j-8)-1}$. Divide by six for a fixed first label. Thus for $b=\max(o,s)<1/5$ set
$$
 W(o,s)=\sum_{j=3}^8\sum_t Q_{j,t}o^t s^{2j-1-t}
 +\frac C5 b^{15}\frac{(5b)^2}{1-(5b)^2}.
$$
The bounds $A<1$ and $5b<1$ are checked throughout the contour and access segment.

## Why two preimages suffice

Use the rectangle $[2.218,2.392]+i[.116,.210]$, counterclockwise, and the target $p_*=.3495+.900i$. On every closed contour subsegment the checker proves
$$
 |g_T|+E<.995,\qquad |g_T-p_*|-E>.0005.
$$
It also verifies that $g_T-p_*$ has winding number two there. Hence $g_X-p_*$ has exactly two zeros counted with multiplicity inside by Rouché, while $|g_X|<.995$ throughout by the maximum modulus principle. The vertical segment $\lambda=2.305+i\eta$, $.210\le\eta\le 2.4$, has the same modulus bound by direct certification. For $\eta\ge2.4$ one has $\Re\lambda^2<0$, $\Im\lambda^2>11$, and $|y/(y-\lambda^2)|\le12/\sqrt{144+121}<.995$. This reaches the activity germ at infinity.

If the density-series pressure $M$ had radius at least $.995$, the identity $M(g_X)=V_X$ near infinity would extend to the rectangle along this access path. But $V_X$ is injective there with nonzero derivative. Indeed
$$
 \Im\frac{g_X}{\lambda}=\int\frac{y\eta(3x^2-\eta^2-y)}{|\lambda(y-\lambda^2)|^2}\,d\nu(y)>0
$$
since $3\cdot2.218^2-.210^2>12$ and the first moment is nonzero. Thus $V_X'$ has strictly negative imaginary part and its segment average between any two distinct points of this convex rectangle cannot vanish. Two distinct preimages contradict injectivity. A double preimage contradicts the derivative identity. This proves the strict upper bound without asserting a simple critical point or locating the nearest singularity. The usual pressure–entropy identity transfers the same radius. For these periodic graphs the disjoint internal block matchings supply perfect matchings, so the existing positive-axis argument applies.

## Checker arithmetic

All complex disks and real upper bounds use scale $10^{15}$. The two downward coordinate roundings after a product or reciprocal are covered by two units of radius. The product uses center times radius in both directions plus the product of radii. The reciprocal uses $r/[|c|(|c|-r)]$ with $|c|$ rounded down. Rounding in every nonnegative upper bound uses integer ceilings. The proposed $h$ disk lies in the lower half-plane and its image is certified strictly inside it for every parameter on the subsegment. The same disks then bound the formulas above. A failed test causes bisection, never acceptance.

For each contour subsegment let $d$ be the disk center enclosing $g_T-p_*$ on that subsegment. Consecutive centers satisfy $|d_{j+1}-d_j|<|d_j|$. The entire image subarc and the corresponding polygon segment from $d_j$ to $d_{j+1}$ therefore lie in the open disk of radius $|d_j|$ about $d_j$, which excludes zero. Straight interpolation gives a homotopy of the two loops. The polygon winding is verified by signed crossings of the positive real ray with the lower endpoints included and upper endpoints excluded. All comparisons use integers.
