# Compressing the congruence lift by a projective conic

For the six and eight colors use the following common progressions. Every positive integer multiplier is allowed.

| site radii, respectively | prime $q$ | common coefficient $C$ for dimensions $1+Ct$ |
| --- | ---: | ---: |
| $108,88$ | $937$ | $4,333,598,878,269,024 < 2^{52}$ |
| $180,180$ | $1,339,567$ | $25,880,547,022,836,258,397,057,295,552,064 < 2^{105}$ |

Here $C=6q^3(q^2-1)$. The minimum nonedge distance is exactly $\sqrt{n/(n-1)}$ and the minimum across distinct blocks among nonedges is exactly $\sqrt{3}$. This construction uses a single invariant projection of the ordinary integral-chain lift. All geometry and dimension statements below concern its image.

## 1. The two finite graphs

Use the integral quaternions of norms $p=5,7$ and the color halves of the quaternion construction in sharp.md. For clarity, these are
$$
 S_5=\{1\pm2i,1\pm2j,1\pm2k\},\qquad
 S_7=\{2\pm i\pm j\pm k\},
$$
split by the sign in the first case and the parity of the number of negative signs in the second. On the two sides of the bipartite graph a color $s$ joins $(x,0)$ to $(xs,1)$, using units modulo scalar units. First use modulus $q$, then $q^2$, each time taking the connected component of $(1,0)$. Write $B_0,X_0$ for the two finite graphs in this order.

Reduction modulo the odd prime $q$ identifies the quaternion algebra with $2\times2$ matrices. Indeed the sets of squares and of negative one minus squares in the field each have size $(q+1)/2$ and intersect. For $u^2+v^2=-1$ send $i$ to the matrix with rows $(0,1),(-1,0)$ and $j$ to the matrix with rows $(u,v),(v,-u)$. These anticommute and square to $-I$, and $1,i,j,ij$ are independent. The norm is the determinant. This realization also lifts to modulus $q^2$ by adjusting a nonzero coordinate of $(u,v)$ by a multiple of $q$. On the black side the alternating products form a group $H$ contained in $\mathrm{PSL}_2(\mathbb F_q)$ since all such norms are squares. This subgroup of the projective group has order $q(q^2-1)/2$, as one sees by counting ordered bases and then taking the square determinant classes modulo scalars. Hence the order $N_0$ of $B_0$ divides $q(q^2-1)$.

For a reduced word of even length $2L$ take the integral alternating product $W=s_1\bar s_2s_3\bar s_4\cdots=x+y_1i+y_2j+y_3k$. It is nonzero modulo $p$. In the displayed matrix model at $p$ every factor is rank one, and every adjacent product has nonzero real part modulo $p$ since the adjacent labels differ. Those real parts are $-3$ or $1$ for five and $1,3$ or $5$ for seven. A product of rank-one matrices with all adjacent products nonzero is nonzero, as seen by their column-row factorizations. In particular $|x|<p^L$, since an integral scalar product would equal $\pm p^L$. Also $x$ is odd. For five each letter is $1$ modulo two, and for seven each is $i+j+k$ whose square is $1$ modulo two.

A return modulo $m=q$ or $q^2$ implies $m\mid y_j$ for all three coordinates. Thus $m^2$ divides $(p^L-x)(p^L+x)$. Since $m$ is a prime power coprime to $2p$, one factor is divisible by $m^2$. That positive factor is even and strictly below $2p^L$, which is impossible for $p^L\le m^2$. This proves simplicity and girth at least $16$ for $B_0$ because $q^2>7^7$. For $X_0$ the girth is at least $2h+2$ whenever $p^h\le q^4$. The two rows of the table use the respective $(h_5,h_7)$ pairs $(17,14)$ and $(29,29)$.

The signed coordinate rotations of determinant one are quaternion automorphisms. For five use the subgroup of coordinate permutations multiplied by the sign of the permutation. For seven use the full proper signed permutation group. These actions preserve or interchange the halves and are transitive on the colors at $(1,0)$. Left translations and side interchange, the latter inverting all labels, give transitivity on vertices in the component. Indeed a left translation composed if necessary with side interchange sends the rooted vertex to any chosen vertex there. The same symmetries operate at both levels. All lift actions used below are among these or their lifts to the auxiliary cyclic coordinate.

## 2. The deck group really has three dimensions

The kernel of projective reduction from modulus $q^2$ to modulus $q$ identifies additively with the space $V$ of pure quaternions over $\mathbb F_q$, by $v\mapsto 1+qv$. The ambient kernel is thus a three-dimensional vector space. Conjugation by a lift of a unit induces ordinary conjugation on $V$. Let $K$ be the subgroup of this kernel obtained by even alternating words. It is an $H$-invariant subspace.

The action of $H$ on $V$ is irreducible. In fact for each independent imaginary color direction $v$, it contains conjugation by $s^2$ from the pair $s,\bar s$. Here $s^2=a+bv$ has $a,b\ne0$ and $v$ is nonisotropic. For five the axis choices are the three coordinate vectors and for seven they are all $(\pm1,\pm1,\pm1)$. These axes span $V$. Conjugation preserves the dot product, fixes exactly the axis, and has no eigenvalue $-1$. The last assertion follows by expanding $(a+bv)w=-w(a+bv)$ for pure $w$, whose pure part forces $2aw=0$. A common invariant nonisotropic line would be fixed pointwise and hence contained in every axis. A common isotropic line must be perpendicular to each axis, since in each case it has eigenvalue different from $1$. Both are impossible. A common invariant plane would give a common invariant line by orthogonal complement.

Here is an elementary argument that $K\ne0$. First $q$ divides $|H|$. Otherwise every nonidentity projective element fixes exactly two points of the projective line over the algebraic closure, since a nonidentity element with a repeated eigenvalue would have order $q$. Take the finitely many exceptional orbits, whose stabilizers have orders $m_1,\ldots,m_b>1$. Counting fixed pairs gives
$$
 \sum_{i=1}^b (1-1/m_i)=2-2/|H|.
$$
Every such point stabilizer is cyclic, since in affine coordinates fixing infinity the multiplier map is injective in a subgroup of order prime to $q$. Also $|H|>60$ by the girth bound, since the vertices at distance two alone give $2n(2n-1)$ distinct black points and those at distance four give $2n(2n-1)^3$ more. If $b=2$ both stabilizers are the whole group. If $b=3$, ordering the $m_i$ forces $(2,2,m)$ or $(2,3,m)$ with $m\le5$, the latter giving $|H|\le60$. The former gives a cyclic subgroup of index two. Other values of $b$ are excluded by the displayed equation. Consequently all squares would commute.

This is impossible. For distinct nonparallel axes the squares of the elements $s^2$ above are $s^4=-7-24v$ for five, with $v=i,j$, and $s^4=-47+8v$ for seven, with $v=i+j+k,i+j-k$. The two products in opposite orders differ by a nonzero cross-product term, and their sum has nonzero pure part. They cannot be projectively equal since their equal nonzero determinants would make the proportionality factor $\pm1$.

Cauchy's theorem now gives a nonidentity element of order $q$ in $H$. It is projectively unipotent. In a lifted basis a representative of any lift, scaled by a unit, has form $I+J+qT$ where $J$ is the elementary upper triangular matrix with only $(1,2)$ equal to one. Its $q$th power is $I+qJ$ modulo $q^2$. Indeed in the terms linear in $qT$ the sum modulo $q$ is $\sum_{a=0}^{q-1}(I+aJ)T(I+(q-1-a)J)=0$ by the sums of powers of degrees zero through two for $q>3$. This proves $K\ne0$. Irreducibility gives $K=V$, and $X_0$ is a regular cover of $B_0$ with deck group $V$ acting by left translation.

## 3. Multipliers of arbitrary positive size

Add the same cyclic coordinate to both levels as follows. On black-to-white edges set $f$ equal to zero or one according to the half, and give reverse edges the opposite value. The displacements of loops at the base root form $u\mathbb Z$ with $u>0$, since alternating a fixed one-valued color with a fixed zero-valued color closes after a positive number of pairs. Use a coordinate modulo $ju$ for any desired $j\ge1$, and take the rooted component of each graph. Denote these graphs by $B,X$. Then $B$ has $N=jN_0$ vertices. Each old symmetry sends $f$ to $\pm f$ plus a gradient of an integral potential, so it lifts by a signed coordinate map plus that potential and an arbitrary constant chosen to land in the rooted component. The lifted group remains transitive on arcs, and all girth bounds remain true.

The map $X\to B$ still has deck group $V$. Indeed the free group of even alternating words can equivalently be taken as the fundamental group of the two-vertex graph with the given parallel colors, based at black. The words closing in $B_0$ form a normal subgroup $L$ of that group. Their images at the next level give all of $V$. The words in $L$ with cyclic increment zero modulo $ju$ form a normal subgroup $L'$ of the full group, and $L/L'$ is cyclic. Their image in $V$ is therefore $H$-invariant and has cyclic quotient in $V$. It cannot be zero since $V$ is noncyclic, so it is all of $V$. This proves the claim. In particular every arc symmetry of $B$ just used has a compatible lift on $X$ by the corresponding left translation, rotation, and optional side interchange. Its action on $V$ by conjugation preserves the quaternion norm.

## 4. Compress the integral homology

In the matrix realization $V$ consists of trace-zero matrices. Use the $J=q+1$ lines $t\in\mathbb P^1(\mathbb F_q)$ and fix a nonzero representative $w_t$ of each. Define
$$
 \chi_t(v)=\det(w_t,vw_t),\qquad
 Y_t=X/\ker\chi_t.
$$
Each $Y_t$ is a connected cyclic $q$-cover of $B$. For fixed $v$ the form $\det(w,vw)$ is homogeneous quadratic in the two entries of $w$, and is nonzero for $v\ne0$, since only scalar matrices preserve every line. The functionals $\chi_t$ are pairwise nonproportional, for example by evaluating on a nonzero rank-one nilpotent with a prescribed unique invariant line. The lifts of the base symmetries permute their kernels. Indeed conjugation by an invertible matrix carries these invariant-line conditions into each other. The signed coordinate rotations act on matrices by algebra automorphisms and hence also by conjugation. For an elementary verification, the images of the two diagonal matrix units are complementary rank-one projectors. Choose a basis in their image lines and rescale one vector to make the image of the first off-diagonal unit standard. The matrix-unit identities force the other off-diagonal image as well.

Record any path from a fixed vertex of $X$ by its tuple of integral edge chains $z_t$ in the graphs $Y_t$, with black-to-white orientation. Its endpoint in $X$ is determined by this tuple, since the $\chi_t$ separate $V$. Take the graph of such records, adding the chain of one edge at a time. Reversal, concatenation with a connecting path, and the lifted symmetries show that this is a connected regular abelian cover of $X$, with the same proper global colors. Equivalently one takes the integral-chain cover of $X$ modulo all cycles with every projected chain zero. Write $P_t$ for orthogonal projection onto the real cycle space of $Y_t$, and give tuples the inner product that averages the individual edge-space inner products over $t$. Place a preliminary center at $Pz=(P_tz_t)_t$.

Let $W$ be the real span of the images of cycles of $X$ under the tuple of edge pushforwards. Then $Pz$ belongs to $W$ for every path, since pushing a cut down under a regular cover gives a cut, by summing the vertex potential over each fiber. The image of the integral cycle lattice is a lattice spanning $W$. It is discrete by integrality and spans since fundamental cycles span the real cycle space. For each endpoint in $X$ there is a single coset of this lattice, because paths between two fixed vertices differ by a cycle and every integral cycle is a path difference, by concatenating rooted fundamental cycles.

To compute $\dim W$ use the adjoint pullbacks of the cycle spaces of the $Y_t$ to $X$. Their common subspace from $B$ has dimension $1+(n-1)N$. For each $t$ the remaining orthogonal complement consists of cycles with zero sums over each edge fiber above $B$. These complements for different $t$ are pairwise orthogonal. On one fiber this is the vanishing average of a product of two mean-zero functions of independent linear forms $\chi_t,\chi_{t'}$ on $V$. Thus the rank of the pushforward map is exactly
$$
 d=1+(n-1)N+(q+1)(n-1)N(q-1)=1+(n-1)Nq^2 .
$$
Since $N_0\mid q(q^2-1)$, the choice $j=6q(q^2-1)t/((n-1)N_0)$ gives every claimed simultaneous dimension.

## 5. Short walks are unchanged

If a closed walk in the record graph has length at most $R$ then it is edge-balanced on $X$. To see this, consider a nonzero coefficient on a lift of a particular base edge in its chain on $X$. There are at most $R-1$ other occupied lifts of the same edge. Each can collide with the chosen lift in at most two of the quotients $Y_t$ by the quadratic property. Since $q+1>2(R-1)$, the chosen lift would be isolated in at least one quotient and could not have coefficient zero there.

For completeness, decorate the record graph by one $K_{n,n}$ per vertex, one port per color, joining equal ports along their edge. A shortest closed site walk whose center walk does not reduce to the empty walk can be taken cyclically without immediate reversals of its external edges. Indeed a reversal uses the same port and its intervening excursion can be deleted. If its length were at most $2R+1$ it would contain at most $R$ external steps, since there is at least one internal step between successive external steps, including at the seam. The center walk projects to a cyclically reduced edge-balanced walk in $X$. Its connected support has minimum degree two and is not a single cycle. For two distinct simple cycles $C,D$ the union has at least $3g_X/2$ edges, since twice its size equals $|C|+|D|+|C\triangle D|$ and the nonempty symmetric difference contains a cycle. Balance now gives at least $3g_X$ external steps.

Equality requires the support to be a theta graph. A fixed simple cycle cannot have a second edge-disjoint cycle, so a further cycle gives a path off it joining two distinct vertices, forming a theta. Its three cycle lengths already require $3g_X/2$ edges. Every edge is used once each way, so at each of the two branch vertices the local transition permutation is a three-cycle. Every unordered pair of incident edges then occurs, including a same-half pair costing at least two internal steps. The total length is at least $6g_X+2$. Since $3g_X\ge R$ in the table, both cases exclude a walk of length at most $2R+1$. This proves the induced-ball assertion by lifting paths from the decorated universal tree. A collision of vertices in the ball would produce such a walk of length at most $2R$, and an extra edge would produce one of length at most $2R+1$.

## 6. Two bounds that ensure separation after projection

For any difference $c=(c_t)$ of path records write $F$ for the common pushforward to $B$. The average squared projected length of an edge is constant by transitivity. By the trace of the cycle projections it equals
$$
 \ell^2=1-1/n+1/(nqN).
$$
Individual edge norms inside a single $Y_t$ may vary, but the value $\ell_{t,e}^2=\|P_t\hat e\|^2$ for a lift $\hat e$ of a base edge $e$ is constant over that edge fiber by deck translations. For each signed unit edge $a$ of $Y_t$ write $(I-P_t)a=\partial^*\phi$. The potential is harmonic except at the endpoints of $a$ and its oscillation is $1-\|P_ta\|^2$. Since $\partial c_t$ is zero or a difference of two unit masses, the maximum principle gives
$$
 |\langle a,(I-P_t)c_t\rangle|\le1-\|P_ta\|^2.
$$
Integrality therefore implies
$$
 \|P_tc_t\|^2\ge\sum_{\hat e}\ell_{t,e}^2 |c_{t,\hat e}|
 \ge \sum_e\ell_{t,e}^2 |F_e|,\qquad
 Q:=\|Pc\|^2/\ell^2\ge \|F\|_1.
$$
The averaging in the last inequality is over a transitive family of covers, so it does not require individual edge transitivity of the $Y_t$.

A separate estimate applies when $F=0$ and $c\ne0$. Then the path difference is a cycle on $X$. In fact its endpoints have the same base vertex and its $V$ displacement is the sum of the edge voltages times $F_e$, hence zero. Choose origins in every vertex fiber of $X$ and a voltage $v_e\in V$ on every black-to-white base edge. Index the lifts of $e$ by the $V$ coordinate at their tail. If $b_{e,v}$ are the integer chain coefficients on $X$ then the coefficient over $e$ at $x\in\mathbb F_q$ in $Y_t$ is
$$
 a_{t,e,x}=\sum_{\chi_t(v)=x} b_{e,v}.
$$
Each such row has integer sum zero. If every entry is divisible by $q$, a nonzero one gives $\|c\|^2\ge q^2/(q+1)>16$. Otherwise take the first index $1\le r\le q-1$ for which some moment
$$
 M_{t,e,r}=\sum_x x^r a_{t,e,x}=\sum_v b_{e,v}\chi_t(v)^r
$$
is nonzero modulo $q$. This index exists by invertibility of the Vandermonde matrix of the field elements. At least $\max(1,q+1-2r)$ lines have a nonzero moment, since for one edge the displayed moment is the evaluation of a nonzero homogeneous polynomial of degree $2r$ on the projective line.

For each such $t$ the $r$th moments are a nonzero circulation on $B$ over $\mathbb F_q$. At a head vertex the incoming coordinates use $x+\chi_t(v_e)$ instead of $x$ and all the lower moments vanish, so the assertion follows by the binomial formula from the exact cycle equations. In particular at least $g_B$ base edges have nonzero moment. On each such edge the sum of the positive entries equals the absolute sum of the negative ones. If that mass were $m<r$, the two multisets of $m$ field elements given by the positive and negative entries would have identical power sums through order $m$. Newton's identities apply because $m<q$ and would make the multisets identical, contradicting the nonzero moment. The sum of squares is thus at least $2r$. Consequently
$$
 \|Pc\|^2=\|c\|^2\ge g_B\frac{2r\max(1,q+1-2r)}{q+1}\ge g_B\ge16.
$$
For the penultimate inequality, when $2r<q+1$ the even integer $2r$ ranges from $2$ to $q-1$, and the concave numerator has minimum $2(q-1)$ there. The case $2r\ge q+1$ is immediate. In all cases a nonzero record above $F=0$ has norm at least four.

When $\|F\|_1=1$, the path difference has endpoints over the endpoints of a single oriented base edge. Subtract its lift from the starting vertex of the difference. The remainder has zero base chain, is a cycle on $X$ by the same voltage argument, and is either zero in the record or has norm at least four. Thus the centers are adjacent or $\|Pc\|\ge4-\ell$ and $Q>9$.

## 7. The Euclidean placement and exact distances

Use the color placement of Contacts, pages 9–10, in the averaged tuple space. In every $Y_t$ divide the indicator of each color by $\sqrt{qN/2}$. The resulting tuples $b_i$ are orthonormal. For the half $H(i)$ define
$$
 r_0=\sqrt{n/(2(n-1))},\qquad
 a_i=r_0\bigl(b_i-n^{-1}\sum_{j\in H(i)}b_j\bigr).
$$
These two orthogonal simplices have radii $1/\sqrt2$, and their span $U$ lies in $W$ by pushing down the same color circulations from $X$. For any path difference $c$ put $Ac=\sum_e F_e a_{\mathrm{color}(e)}$. This equals $r_0\sqrt{qN/2}\,P_U c$, where $P_U$ is orthogonal projection in the averaged metric. Set
$$
 \eta=1/(\ell r_0\sqrt{qN/2}),\qquad s^2=1/(2-\eta^2),\qquad
 X(z,i)=\frac{s}{\ell}(P-P_U)z+3Az+\epsilon_v a_i
$$
with $\epsilon_v=1$ on black and $-1$ on white. Here $1/2<s^2<1$. The linear part is positive and invertible on $W$, so the period lattice remains full rank, with finitely many sites per cell. Signed permutations of colors and of the quotient coordinates preserve the decomposition and send $a_i$ to the permuted vector with sign accounting for side interchange. They lift to affine isometries by adding a connecting path. Together with the period translations they act transitively on ports because the finite symmetry group acts transitively on arcs.

Write $h=\|F\|_1$, $A_0=Ac$ and $D_0=2A_0+\epsilon_{v'}a_l-\epsilon_v a_i$. Expansion in the two orthogonal summands gives squared site distance
$$
 D^2=s^2 Q+2(1-s^2)\|A_0\|^2+2\langle A_0,D_0\rangle+\|D_0\|^2.
$$
All terms are nonnegative. In each nonconstant half of the integer color totals $w_i$ at least $n-1$ pairs differ. Its contribution to $\|A_0\|^2$ is $r_0^2\sum_{i<j}(w_i-w_j)^2/n\ge1/2$, so any nonzero $A_0$ has norm at least $1/\sqrt2$. This proves the cross-term assertion by Cauchy–Schwarz.

For genuine adjacency $Q=1$, $A_0=\pm a_j$ for the correct color $j$, and the first two terms sum to one. The matching ports give $D_0=0$. With one wrong label the remaining terms sum to twice the squared separation of the correct and wrong simplex vectors, at least two with equality for opposite halves. With both labels wrong, projection onto the correct vector gives $\|D_0\|^2\ge2$. Within a single block the offsets give exactly the desired unit cross distances and the same-half distance $\sqrt{n/(n-1)}$.

For all other pairs of centers, $h=0,1$ gives $Q>9$ by Section 6. If $h\ge6$ then $Q\ge h$ suffices. If $h=5$, the signed total over all colors is odd and is therefore $\pm1$ by the endpoint equation. Both halves cannot be constant, and $D^2\ge1+4s^2>3$.

When $2\le h\le4$ the base chain is a directed simple path of length $h$. Indeed its support is a forest by the girth, and a chain on a forest with the given boundary is uniquely the unit path. At $h=2$ the vector $A_0$ equals $\pm(a_j-a_k)$ for two distinct colors. The extreme scalar products with this vector among the offsets occur at $j,k$. The endpoint signs agree, so $\langle A_0,D_0\rangle\ge\|A_0\|^2\ge1$ and $\|D_0\|\ge1$. This gives $D^2\ge5$. At $h=3$ the signed color sum is up to sign $a_j-a_k+a_l$ with $j,l\ne k$. Its squared norm is at least $3/2-1/(n-1)\ge1$. At $h=4$ the alternating counts cannot all vanish since the third color differs from both the second and the fourth. If both halves are nonconstant each contributes at least $1/2$. Otherwise the constant half is zero since the absolute value of its total is at most two, and the nonzero half has total zero and contributes at least $n/(n-1)$. In both cases $\|A_0\|\ge1$ gives $2\langle A_0,D_0\rangle\ge2(2-\sqrt2)>1$, and $D^2>3s^2+2(1-s^2)+1>3$.

Thus the distinct points have exactly the intended contacts. The site graph is connected, has degree $n+1$, and is bipartite by the product of the block side and the port half. Its full period rank, transitivity, local balls and both asserted minima follow.
