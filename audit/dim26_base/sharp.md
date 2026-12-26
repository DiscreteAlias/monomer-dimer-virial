# A radius endpoint and smaller simultaneous progressions

These two improvements concern simple finite bipartite bases with global proper colors. They require directed-edge transitivity by a group of automorphisms permuting those colors and preserving the unordered two halves. This is the symmetry used on pages 9–10 of Contacts. The stronger stabilizer hypothesis for pages 3–5 is not asserted for the new graphs.

## The radius endpoint

Let the base have even girth $g$. The decorated integral-chain lift and the decorated universal tree have isomorphic induced balls through **radius $3g$**, for every site. More precisely every closed site walk with nontrivial reduced center projection has length at least $6g+2$.

To prove this, choose a shortest such walk, allowing any root. Its cyclic sequence of external edges has no immediate reversal in the lifted centers. Indeed a reversal would leave a block at a given port and return to that same port through the same matching edge. Deleting that whole subwalk preserves nontriviality of the center class. The same argument works across the seam by cyclically shifting the start. Projection from lifted to finite centers preserves this nonbacktracking property by local bijectivity. The projected finite walk is balanced on every edge because the lift is by integral chains.

Write $b$ for the number of external steps, and $E$ for the edge count of the connected support downstairs. The support has minimum degree two and cannot be a cycle. For two distinct simple cycles $C,D$ in it,
$$
 b\ge 2E\ge 2|C\cup D|=|C|+|D|+|C\triangle D|\ge 3g.
$$
The last term includes a nonempty even subgraph, which contains a cycle. There is at least one internal step between any two successive external steps, including at the seam. Thus $b>3g$ suffices.

If $b=3g$, every used edge occurs exactly once in each direction and $E=3g/2$. The support must be a theta graph. Indeed, take a simple cycle $C$ in it. No second edge-disjoint cycle is possible since $2g>E$. A further simple cycle must therefore give a path outside $C$ between two distinct vertices of $C$, meeting $C$ only at the endpoints. This forms a theta with $C$. Summing the three cycle lengths of that theta already forces at least $3g/2$ edges, leaving no other edge in the support.

At each of the two branch vertices the cyclic walk gives a permutation of its three incident support edges, mapping arrivals to departures. Each occurs once in each role. The permutation has no fixed point, so is a three-cycle. Every unordered pair occurs, and at least one such pair is in the same half. This costs at least two internal steps at that visit, an extra step at each branch. Visits may be at different center lifts, but the half labels at all these lifts agree with those downstairs. The bound $6g+2$ follows.

The decorated universal tree maps to the decorated integral-chain lift by a graph covering. A vertex collision in a radius-$R$ ball gives a walk of length at most $2R$ whose lift does not close, and an extra induced edge gives one of length at most $2R+1$. A walk lifts closed whenever its center projection reduces to the empty walk, since a block has one copy of each port. Paths from a root lift, so the restricted ball map is also surjective. This proves the endpoint.

## A projective quaternion base

Let $p=5$ for $k=6$ and $p=7$ for $k=8$. Use the integral Hamilton quaternions with norm $x\bar x$ and the color sets
$$
 S_5=\{1\pm2i,1\pm2j,1\pm2k\},\qquad
 S_7=\{2\pm i\pm j\pm k\}.
$$
Every color has norm $p$. For six colors split by sign, and for eight split by parity of the number of minus signs. Inversion modulo scalars is conjugation, hence globally swaps the halves. For six colors the proper signed coordinate permutations $\pi\mapsto\operatorname{sgn}(\pi)\pi$ are transitive. For eight the proper signed permutation group is transitive, and permutes the halves because the parity change depends only on the signed permutation. Proper signed permutations give quaternion automorphisms by the dot and cross product formulas.

### Why a reduced word cannot be scalar over the integers

A reduced color walk starting on side zero has alternating product
$$
 W=s_1\bar s_2s_3\bar s_4\cdots,
$$
where neighboring labels differ. Its reduction modulo $p$ is nonzero. To see this, identify the quaternion ring modulo $p$ with two-by-two matrices by sending $i,j$ to
$$
 \begin{pmatrix}0&1\\-1&0\end{pmatrix},
 \qquad \begin{pmatrix}u&v\\v&-u\end{pmatrix},
$$
where $(u,v)=(2,0)$ modulo five or $(3,2)$ modulo seven. These anti-commute, square to $-I$, and together with $I,ij$ give a basis. The norm is determinant. Every letter is nonzero of rank one. Every adjacent product is nonzero since its real part is $-3$ or $1$ for distinct labels at five, and $1,3$ or $5$ at seven. A product of rank-one matrices is nonzero when all consecutive products are nonzero, by writing each matrix as a column times a row. For length $2L>0$, $W=x+y_1i+y_2j+y_3k$ has norm $p^{2L}$, and therefore cannot be the scalar $\pm p^L$, which vanishes modulo $p$. In particular $|x|<p^L$.

### Finite quotient and its order

Work modulo $2^a$ for $a\ge4$. Take the full group of quaternion units modulo odd scalars. Further divide by the order-two class
$$
 \kappa=1+2^{a-1}(i+j+k).
$$
It is central, since quaternion commutators have even coefficients, and is fixed by every signed permutation modulo $2^a$. Write $G$ for the resulting group.

Use the connected component of $(1,0)$ in the graph with vertices $(z,0),(z,1)$ for $z\in G$, and matching of color $s$ from $(z,0)$ to $(zs,1)$. The left translations, color rotations, and side interchange $(z,b)\mapsto(z,1-b)$ preserve the full graph with its unordered pair of color halves. The side interchange inverts all colors. A suitable left translation, composed if needed with the side interchange, sends $(1,0)$ to any desired vertex of its component, hence preserves that component. The rotations fix $(1,0)$ and act transitively on the colors. This proves directed-edge transitivity once simplicity is shown below.

Before dividing by $\kappa$, the even alternating products lie in the subgroup of classes with odd real part, even imaginary coordinates and norm $1\bmod 8$. The first two conditions follow by multiplying pairs explicitly and are preserved under multiplication. The norm condition follows from $p^2=1\bmod8$ and is invariant under odd scalars. Normalize the real part uniquely to one. Then the three even coordinates, after division by two, have even sum. This gives exactly $2^{3a-4}$ classes. The subgroup contains $\kappa$. In $G$ the vertices of side zero in the chosen component form the subgroup generated by $st^{-1}$ for $s,t\in S_p$. Its order divides $2^{3a-5}$. Side one is a coset of equal size, so the base order $N$ divides $2^{3a-4}$.

### Girth test

A closed reduced walk of length $2L$ starting on side zero would have the above integral product $W$ in one of two projective classes. In both cases $x$ is odd.
* In the scalar class, all $y_i$ are divisible by $2^a$. Hence $2^{2a}$ divides $(p^L-x)(p^L+x)$. Both positive factors are even and exactly one is divisible by four. Thus one is at least $2^{2a-1}$, impossible if $p^L\le 2^{2a-2}$.
* In the $\kappa$ class, each $y_i$ divided by $2^{a-1}$ is an odd integer. The squared norm of these three integers is $3\bmod8$. The product $(p^L-x)(p^L+x)$ now has exact two-adic valuation $2a-2$. Write the higher-valuation factor as $2^{2a-3}c$ with $c$ positive and odd. Division of the product by $2^{2a-2}$ gives
$$
 3\equiv c(p^L-2^{2a-4}c)\pmod 8,\qquad 0<c<p^L/2^{2a-4}.
$$
If $p^L\le3\cdot2^{2a-4}$, only $c=1$ is possible. But powers of five and seven are never $3\bmod8$.

It follows that $p^H\le3\cdot2^{2a-4}$ suffices to exclude closed reduced walks of every even length $2$ through $2H$. This excludes parallel colors. The bipartite simple graph has girth at least $2H+2$.

| $k$ | $R$ | $p$ | $H$ | $a$ | $3a-4$ | $3(2H+2)$ |
| --- | --- | --- | --- | --- | --- | --- |
| 6 | 108 | 5 | 17 | 21 | 59 | 108 |
| 8 | 88  | 7 | 14 | 21 | 59 | 90 |
| 6 | 180 | 5 | 29 | 35 | 101 | 180 |
| 8 | 180 | 7 | 29 | 42 | 122 | 180 |

### Multiplying the order

Orient edges from side zero to side one. Let $f$ give each oriented edge the value zero or one according to its half and the reverse edge the negative value. Closed walks at a root give a subgroup $u\mathbb Z$ of integral displacements, with $u>0$. Indeed repeatedly following a fixed color from the one-valued half forward and a fixed color from the zero-valued half backward eventually returns, since the two-step action is a permutation of a finite set.

For any $j\ge1$, use the connected component of the rooted vertex at coordinate zero in the cover with cyclic coordinate modulo $ju$, incrementing by $f$ on each edge. Over every vertex the attainable coordinates are one coset of $u\mathbb Z/(ju\mathbb Z)$, giving exactly $j$ sheets. Each base symmetry above transforms $f$ to $\pm f$ plus a vertex gradient: reversing sides negates it and swapping halves sends it to $d\epsilon-f$, with $\epsilon$ the side indicator. Thus a base symmetry lifts to the coordinate map $t\mapsto\pm t+\phi(v)+c$ for the appropriate potential $\phi$ and constant $c$. Taking $c$ to send the rooted vertex to any prescribed lift of its image preserves the chosen component. Directed-edge transitivity, proper global colors, and the girth lower bound all persist.

This proof uses no normality assumption about the stabilizer of an alternating color word. Each rank is $1+(n-1)jN$. Taking the common multiple of the order bounds times $n-1$ yields progressions
$$
 1+3\cdot2^{60}t\quad ((108,88)),\qquad
 1+3\cdot2^{122}t\quad ((180,180)),\qquad t\ge1.
$$
These include all previously stated dimensions for these radii.

## Smaller finite bases for the two finite orders

The separate checker `small_check.py` proves the following finite statements. Length here denotes the length of a shortest closed decorated walk with nontrivial reduced center projection on the integral-chain lift. The order threshold in the first row is 83 and in the second row is 45.

| $k$ | modulus | colors | quotient after odd scalars | base order | girth lower bound | length lower bound |
| --- | --- | --- | --- | --- | --- | --- |
| 6 | 128 | $2\pm i,2\pm j,2\pm k$ | $\langle\kappa\rangle$ | 131072 | 12 | 84 |
| 8 | 32 | $2\pm i\pm j\pm k$ | $1+16z$ for imaginary binary $z$ of even weight | 1024 | 6 | 46 |

The first row changes the six colors from the large-radius proof. The rotations, halves, side interchange and connected-component arguments remain valid. Both displayed quotient subgroups are central and stable under the rotations. In the second row there are four classes in the subgroup, including the identity.

### Reduction to a short finite check

Use the shortest closed walk and balanced support argument in the endpoint proof. Between successive external edges it needs at least one internal step, plus one more whenever their two half labels agree. If the displayed length bound fails, $4E$ is below the threshold. Thus $E\le20$ for six colors and $E\le11$ for eight.

For eight colors $E=11$ is impossible. It would require exactly 22 external steps, every edge once each way, and no equal-half transition. Indeed any extra steps beyond the baseline of 44 would have to be at most one, and the decorated graph is bipartite using the product of side and half signs. At every vertex of the support the number of incident edges of each half would then be equal. This gives an even graph with at least two edge-disjoint cycles, requiring at least 12 edges.

We are left with $E\le20$ at girth 12 and $E\le10$ at girth 6. In both cases cycle rank at least three is impossible. Taking three binary independent cycles, each of their seven nonzero sums contains at least $g$ edges, and each edge occurs in at most four sums, so $4E\ge7g$ would follow. The support has rank two and contains a theta as in the endpoint proof since $E<2g$. It equals that theta, since any further edge in a connected minimum-degree-two enlargement would increase the cycle rank.

Let $a,b,c$ be the three path lengths, sorted. Every pair sums to at least $g$ and all three have the same parity. This leaves the following possibilities, with $h$ the total count of equal-half transitions internal to the three paths, counted once per path.

| colors | $(a,b,c)$ | largest $h$ that could fail |
| --- | --- | --- |
| 6 | $(6,6,6)$ | 4 |
| 6 | $(5,7,7)$ | 2 |
| 6 | $(4,8,8),(6,6,8)$ | 0 |
| 8 | $(3,3,3)$ | 3 |
| 8 | $(2,4,4)$ | 1 |

Every path has to be traversed once each way. Extra traversals would add at least $4a$ steps to $4(a+b+c)$, reaching or exceeding the length threshold in each row. At either branch vertex the arrival-to-departure permutation is a three-cycle. Its contribution $w$ of same-half turns is three when all three incident path colors are in the same half and one otherwise. Thus the length is at least
$$
 4(a+b+c)+2h+w_{\rm start}+w_{\rm end}.
$$
This proves the last column by using $w\ge1$.

### Exact enumeration

Run `python3 small_check.py` with assertions enabled. The script counts the side-zero subgroup by closure under right multiplication by $s\bar s_0$, which generate all even products projectively. For the six-color case each even-product quaternion has exactly one odd coordinate modulo two, since the colors reduce to coordinate units. For eight colors it reduces to the real unit. Normalize the odd coordinate to one. Multiplying by a quotient class toggles the top bits of the remaining three coordinates, permuted according to the odd coordinate. Thus in row one one may toggle all three and in row two one may toggle any two. The function `norm` selects a unique representative in both cases.

The script checks injectivity of the rooted reduced-word ball of depth $g/2-1$ by exact arithmetic, proving the girth bound by transitivity and bipartiteness. It also groups admissible reduced paths by their endpoint from a fixed root. Odd endpoints are compared after right multiplication by the same inverse color projectively. The path pruning uses the table, allowing for the maximal $h$ at each length and its possible extensions. It checks all triples with distinct initial colors and distinct terminal colors in each group. This includes every possible violating theta, since a branch can be moved to the root. Counts from `small_check.log` are 4687 and 65 distinct rooted-ball vertices, 85950 and 2112 candidate paths, and 3370 and 1608 triples checked. None violates the displayed bounds.

Any covering of these bases retains the two length lower bounds. A balanced nonbacktracking projected walk remains balanced and nonbacktracking after further projection, with unchanged colors, so the same exclusion applies. In particular the multiplier construction works, and the common dimensions are $1+3\cdot2^{18}t$ for all $t\ge1$. The finite-order tests here do not by themselves give the longer-radius conclusions.
