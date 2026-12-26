# Follow-up audit and multigraph extension

This note follows the independent derivation. It uses $k=\|c\|^2$,
$q=\|u(a)\|^2$, $f=(n-1)(N-2)+1$ and $b=\epsilon\cdot a$ as there. Thus
$k$ is the $t$ of Contacts.tex, and $q$ is its $\|Ac\|^2$.

## Audit of the supplied simple-base proof

The color placements on pages 9 and 10 of Contacts.tex and the square
correction on page 11 agree with their stated norm expansions. In particular,
the page 10 factor $s^2/\ell^2$ equals $nN/(2f)$ in the independent argument.
The flow report's use of the maximum principle is legitimate for arbitrary
integral chains, including disconnected circulations. A three- or four-edge
difference on a simple bipartite base is a trail, possibly a four-cycle,
because any nonzero circulation uses at least four edges. The square
supplement's two depth-four trees about an edge have the required disjoint
vertices when girth is at least ten. The allowed extra edges at their outer
boundaries do not enter the level sums. Its superadditivity is valid for
disjoint successive path segments. I found no error in the supplied distance
claims under their stated assumptions. The alternative proof in independent.md
lowers the square girth hypothesis to six by changing the sign coefficient.

## Exact criterion for the page 10 placement on parallel-edge bases

Keep all hypotheses on the properly colored bipartite base and its symmetries
except simplicity. Assume $n\ge3$ and that some edge has a parallel mate.
For the specific page 10 placement, the smallest interblock nonedge distance
is $\sqrt3$ **if and only if**
$$
 (n-2)N\le4n-6. \tag{M}
$$
This is not an impossibility statement for other placements.

For $N\ge4$, the proof of (1)–(4) in independent.md still holds. All edge
coordinates are separate, including those of parallel edges. Only the
short-chain classification needs repair. The bound for $q\ge1,k\ge2$
continues to work because $2(n-1)/f<2/(N-2)\le1$. The cases $k\ge5$ follow
as before. At $k=2$ a path or two-cycle uses distinct colors. At $k=3,4$
a coefficient of magnitude two by itself violates the boundary condition.
Consequently a path/circuit decomposition accounts for exactly $k$ individual
edges.

* For $k=3,q=1/2$, one has $a=e_i$ after choosing the positive direction,
  since $2n-1>3$. A simple three-path cannot have this count. The only
  possibility is a unit edge plus a two-cycle. Its endpoints are adjacent,
  so $R=(N-1)/(nN)$. The least color contribution is $1/2$, attained with
  both labels $i$. Its residual contribution is $1/2+nN/f$ by (1).
  Thus the least squared distance is $1+nN/f$, at least three precisely
  under (M). Conversely let $e_i,e_j$ be parallel and $f_j$ another edge of
  color $j$, which exists because $N\ge4$. Then $c=e_i-e_j+f_j$ realizes
  this case. The two-cycle is disconnected from the other edge.
* For $k=4,q=0$, the count $a$ must vanish since $2n>4$. A simple four-path
  cannot have zero count, so there is a circulation and the remaining path
  has length at most two. Hence $R\le2(N-1)/(nN)$. The residual contribution
  alone is at least $((2n-1)N+1)/f$. Subtracting $3f$ from the numerator
  gives $6n-8-(n-2)N>0$ under (M).

For $N=2$ there are just two vertices and $2n$ individually colored parallel
edges. Now $a=c$ and the full squared contribution outside $U_*$ is $b^2/2$,
because $f=1$ and $W$ is the sign line. The following direct argument even
allows $n=2$.

* If $q\ge1,b\ne0$, the total is at least
  $(3-\sqrt2)^2+1/2>3$. If $q\ge1,b=0$, the two halves separately have
  zero sum, and $q\ge n/(n-1)$. The endpoints have the same sign. The
  endpoint correction has norm at most $\sqrt{n/(n-1)}$, so the total is
  at least $4n/(n-1)$.
* If $q<1$, then $a=t\epsilon$ or $a=e_i+t\epsilon$. A nonzero $t$ implies
  $|b|\ge2n-1$, which suffices. For $t=0$ the blocks coincide or are adjacent.

The check of adjacent blocks still gives equality at $\sqrt3$. The deck
lattice, full dimension and transitivity proofs are unchanged. Distinct
parallel edges in the finite base give distinct lifted neighbors. A translation
preserves blocks since internal bonds are precisely the bonds lying on
four-cycles of the decorated graph. Distinct directed projected edges remain
distinct by $\ell^2>1/2$ and the cut Gram bound, so the invertible center
map preserves this distinction. The period argument therefore also survives.

An explicit failing control is $C_8$ with three parallel edges on every
interface, the two global halves alternating on successive interfaces.
The dihedral action and global within-half permutations give the required
symmetry. Here the disconnected three-edge chain above gives $D^2=37/13<3$.

## Target bases

For $K_{m,m}$ with $2n/m$ parallel edges per pair, put $N=2m$. Use color
$(v-u\pmod m,j)$ on the $j$th edge from $u$ to $v$. For $m=3,n=3$ the
halves are determined by $j$. For $m=2$ they are determined by the difference.
For $m=1$ split the labels equally. Independent translations in the two
vertex classes, global permutations of parallel labels respecting the unordered
halves, and exchanging the two classes act transitively on arcs and preserve the unordered halves.
All five examples satisfy (M). The exact minimal squared distances in the
short-chain enumeration are as follows, with matched bonds excluded.

| $n$ | $m$ | dimension | $k=1$ | $k=2$ | $k=3$ | $k=4$ |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 13 | 3 | 47/9 | 3 | 4 |
| 3 | 2 | 9 | 3 | 26/5 | 17/5 | 24/5 |
| 4 | 2 | 13 | 3 | 36/7 | 23/7 | 32/7 |
| 3 | 1 | 5 | 3 | 6 | 11 | 12 |
| 4 | 1 | 7 | 3 | 16/3 | 11 | 49/3 |

Run `python3 multigraph.py` beside `verify.py` to reproduce the exact counts
and these minima. The analytical proof covers all larger differences.
