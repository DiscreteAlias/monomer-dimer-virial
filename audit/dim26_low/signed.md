# A second compression using signed permutation matrices

This argument uses the 2-adic quotient of sharp.md and the placement and odd-prime arguments of congruence.md. It retains both sharp minima and improves the simultaneous progression $d=1+Ct$ as follows.

| Site radii | $a$ | $q$ | $C$ |
| --- | ---: | ---: | ---: |
| $108,88$ | 9 | 4,789 | $577,407,232,770,048 < 2^{50}$ |
| $180,180$ | 16 | 63,233,689 | $211,027,043,999,967,334,310,709,559,296 < 2^{98}$ |

All finite inequalities and congruence tests are checked exactly in verify_signed.py.

## Finite quotients and girth

Use the bipartite quaternion graphs of sharp.md modulo $2^a$ with the quotient by $\kappa$ and the cyclic multiplier $j$. Denote this base by $B$, with $N=jN_0$ vertices and $N_0\mid2^{3a-4}$. For $p=5,7$ write $k=p+1=2n$. Let $L_0$ be maximal with $p^{L_0}\le3\cdot2^{2a-4}$. Then the base girth is at least $g=2L_0+2$, giving $14,12$ and $26,22$ respectively. The vertex tree through depth five gives $N>1000$ in degree six and $N>20000$ in degree eight.

Both primes $q$ are one modulo four and both five and seven are squares modulo $q$. Take the matrix model in Section 1 of congruence.md, and let $G_s$ be the matrix of $s/\sqrt p$ in $G=\mathrm{PSL}_2(\mathbb F_q)$ for each color $s$. Thus $G_{\bar s}=G_s^{-1}$. Above $B$ take the graph $X$ with sheet $h\in G$ updated by right multiplication by $G_s$ from black to white.

This graph is connected. Sections 1–2 of congruence.md prove that the unrestricted even alternating words modulo $q$ contain a nonidentity unipotent and their conjugation action on trace-zero matrices is irreducible. Hence they cannot fix the unique projective point of that unipotent, as it gives an invariant nilpotent line. Conjugation gives a second unipotent fixing a different point. With the two points as coordinate axes, their powers give every upper and lower elementary matrix since $q$ is prime. These generate $G$ by elimination. This group is perfect, since conjugating by the diagonal matrix with entries $2,1/2$ multiplies upper elementary parameters by four, making all upper elementary matrices commutators, and likewise for lower ones. The subgroup of even words closing in $B$ is normal with solvable quotient, by the joint homomorphism to the 2-group and cyclic increment group. Its image is therefore all of $G$. Color rotations lift to simultaneous conjugations by invertible matrices, as in Section 4 of congruence.md. Side interchange uses inverse colors and the other base symmetries leave the color labels fixed or apply the stated rotations. Left translations on the sheet give arc transitivity.

Use $H_5,H_7=17,14$ or $29,29$ in the respective rows. A reduced return of length $2L\le2H_p$ has real quaternion part $x$ with $|x|<b=p^L$. Choose the overall sign making $b-x$ the factor of higher 2-adic valuation. In the scalar and $\kappa$ cases respectively set $u=2^{2a-2},2^{2a-4}$. The argument of sharp.md gives $b-x=2uc$ with $0<c<b/u$, and in the $\kappa$ case $bc\equiv3\pmod8$. The odd-prime scalar condition forces $q^2\mid c(b-uc)$, hence either $c\equiv0$ or $c\equiv b/u\pmod{q^2}$. Enumerating these progressions in the indicated interval gives no scalar candidate. For $c\equiv0$ the only possible odd multiple in the $\kappa$ case is $q^2$ by $b\le3\cdot2^{2a-4}q^2$, and $bq^2$ cannot be three modulo eight. For the other progression the complete lists of pairs $(L,bc\bmod8)$ for $(a,p)=(9,5),(9,7),(16,5),(16,7)$ are respectively
$$
 [(17,1),(17,6)],\quad[(13,1),(14,1),(14,2)],\quad[],\quad[(29,7),(29,6),(29,5)].
$$
Thus $X$ has girth at least $2H_p+2$. This check allows different signs at the two moduli.

## Matrix records and rank

Let $J=q+1$ and take row representatives $w_t$ of the lines in $\mathbb P^1(\mathbb F_q)$. For an invertible matrix $h$ define the signed permutation $e_t\rho(h)=\chi(\lambda)e_{th}$ when $w_t h=\lambda w_{th}$, where $\chi$ is the quadratic character. As $\chi(-1)=1$ this gives a faithful representation of $G$. There is no fixed vector, since each line can be scaled by a nonsquare by a determinant-one matrix fixing it.

The real span $\mathcal A$ of $\rho(G)$ has dimension $D=J^2/2$. Indeed the symmetric matrix $K_{tu}=\chi(\det(w_t,w_u))$ commutes with the representation, putting $\chi(0)=0$. The commutant is spanned by $I,K$ by transitivity on ordered pairs of distinct lines. Also $K^2=qI$, as off-diagonal sums reduce to a multiple of $\sum_{c\ne0}\chi(c)$ by writing the other lines as $w_t+cw_u$. Its trace is zero, so both eigenspaces have dimension $J/2$. The transpose-closed algebra $\mathcal A$ equals its double commutant. Indeed on $J$ copies of the column space the orthogonal projection onto the tuples $(Ae_1,\ldots,Ae_J)$ for $A\in\mathcal A$ commutes with the diagonal action of the algebra, so its blocks are in the commutant. Any matrix in the double commutant acting diagonally thus preserves this space. Apply it to the tuple of basis vectors to prove membership in the algebra. The double commutant consists of arbitrary operators within the two eigenspaces, proving the dimension.

For a path on $X$ record its black-to-white integer edge chain $z_{e,h}$ by
$$
 F_e=\sum_h z_{e,h},\qquad M_e=\sum_h z_{e,h}\rho(h).
$$
The matrix boundary contributes $-M_e$ at the black tail and $M_e\rho(G_s)$ at the white head. For a path these and the scalar boundary determine its endpoint by faithfulness. Use the graph of records as in Section 4 of congruence.md. Equip the record spaces with squared norm
$$
 \tau\|F\|^2+(1-\tau)J^{-1}\sum_e\|M_e\|_{\mathrm F}^2,\qquad \tau=1/4.
$$
Let $P_B,P_\rho$ denote orthogonal cycle projections. The latter acts separately on rows as the cycle projection of a signed graph on $B\times\mathbb P^1$ with signed edge incidence $-e_{x,t}+\chi(\lambda)e_{y,tG_s}$. The corresponding incidence has full row rank because a parallel vertex field would give a fixed vector under all monodromy matrices $\rho(G)$. The same holds for incidence with values in $\mathcal A$, which is closed under the right multiplications and their inverses, so the rowwise projection preserves that space.

The real edge map onto scalar and matrix records is jointly surjective since the average of $\rho(G)$ is zero. It sends cycles to cycles and cuts to cuts, the latter by summing the potentials with weights $1,\rho(h)$ and changing variables at each head. Hence it maps the cycle space onto the full direct sum of cycle spaces by orthogonal decomposition of preimages. The integer cycle image is discrete and spans this space, with one coset per endpoint as in congruence.md. Its rank is
$$
 d=1+(n-1)N(1+D).
$$
All arc symmetries preserve the splitting and metric by signed permutations, conjugations or orthogonal left and right multiplication. Edge reversal uses the updated sheet $hG_s$ and negates the coefficient. Choice of $j$ thus gives every listed dimension, with $C=3\cdot2^{3a-3}(1+D)$.

A closed record walk through length $R$ is balanced on $X$. A nonzero coefficient above an edge at sheet $h$ can be isolated in some matrix row, since any other occupied sheet agrees in column only at the at most two fixed lines of their nontrivial projective quotient, and $J>2(R-1)$. Now apply Section 5 of congruence.md including the theta endpoint argument.

## Projection estimates

Let $r_{e,t}$ be the diagonal entry of the signed row gradient projection $I-P_\rho$ above edge $e$ and line $t$. Its average over $t$ for each $e$ is $r=1/n$, by arc symmetry and trace $NJ$. A genuine edge has one signed unit per matrix row with all starting line coordinates represented, so its mixed squared projected norm is $\ell^2=1-r+\tau/(nN)$. Put
$$
 \alpha=\tau(1-r+1/(nN))/\ell^2>1/4,\qquad \beta=(1-\tau)/\ell^2 .
$$
For any record difference write $h=\|F\|_1$ and $Q$ for the mixed squared projected norm divided by $\ell^2$. The scalar maximum principle gives $Q\ge\alpha h+\beta J^{-1}\|P_\rho M\|_{\mathrm F}^2$.

The two outward trees through depth $L_0-1$ at a signed edge are disjoint without extra edges by the girth bound. Switch signs there to make edges positive. Give the endpoints opposite potentials, decaying harmonically to zero at depth $L_0$ and zero elsewhere, normalized to the unit dipole Laplacian at the endpoints. The gradient $u$ has squared norm equal to its central drop
$$
 r_* =2(p^{L_0}-1)/((p+1)p^{L_0}-2).
$$
Indeed each outward tree has resistance $\sum_{j=1}^{L_0}p^{-j}$ to the zero boundary, and the central unit edge is parallel to the series of the two trees. Off the two central endpoints the potential has absolute value at most $r_*/(2p)$ by the radial solution proportional to $p^{-j}-p^{-L_0}$. For that signed unit edge $a$ the identity $\|(I-P_\rho)a-u\|^2=r_{e,t}-r_*$ follows by taking the scalar product with $u$. Thus
$$
 r_*\le r_{e,t}\le r+q(r-r_*)=:r_{\max}.
$$

For a signed row chain $m$ from a path difference, its boundary is a difference of two signed unit masses. If $(I-P_\rho)a=\partial^*\phi$, the absolute maximum of the potential occurs at an endpoint by harmonicity. After switching that edge positive its endpoint values have opposite weak signs, since each column of the symmetric inverse signed Laplacian has absolute maximum at the source by the same maximum principle, and positive diagonal. Subtract the source columns to obtain the assertion. The maximum principle follows by propagating an absolute maximum along every edge until reaching a source. Hence $\max |\phi|\le r_{e,t}$ and $|\langle a,(I-P_\rho)m\rangle|\le2r_{e,t}$. Integrality gives
$$
 \|P_\rho m\|^2\ge \varphi\|m\|_1,\qquad \varphi=1-2r_{\max}.
$$

For a canonical lift $M^0$ of a simple base path of length $b<g$ one has $J^{-1}\|P_\rho M^0\|_{\mathrm F}^2\ge (1-r)b$. This is immediate for zero or one edge. For $b\ge2$, the local gradient at each path edge has absolute scalar product with its row path at most $r_*(1+1/p)/2$, since both path endpoints cannot be that edge's endpoints. The error in this scalar product is bounded by $\sqrt{b(r_{e,t}-r_*)}$. At each step all starting line coordinates occur once, so averaging the error bounds it by $\sqrt{b(r-r_*)}$. For the four parameter sets $r_*(1+1/p)/2+\sqrt{g(r-r_*)}\le r$. Sum these bounds over steps to obtain the claim.

## Arbitrary path differences

Modulo $q$ the column space of evaluations of homogeneous polynomials of degree $(q-1)/2$ at the $w_t$ is invariant under $\rho(G)$ by Euler's criterion. Its dimension is $J/2$ and every nonzero vector has at least $J/2+1$ nonzero coordinates by the projective root bound. The perpendicular space has the same support bound since interpolation at any $J/2$ lines is possible by products of linear forms. Consequently if an integral linear combination of the representation matrices has fewer than $J/2$ nonzero rows, its reduction kills this evaluation space. Each nonzero integer row then has either at least $J/2+1$ nonzero entries or an entry of absolute value at least $q$.

Let $b$ count the base edges where $F_e$ is odd. The parity of the sum of entries of each row above an edge equals the parity of $F_e$. Hence every row has $\ell^1$ norm at least $b$. For $b\ge g$ we have $Q\ge(\alpha+\beta\varphi)g>6$. Otherwise the odd support is a forest with only the prescribed odd boundary vertices, hence a simple path or empty. Lift it canonically from the initial sheet giving $F^0,M^0$. If $F\ne F^0$ the difference is twice a nonzero integral circulation, so $Q\ge\alpha(2g-b)+\beta\varphi b>6$. We may assume $F=F^0$.

If the terminal sheet differs from the canonical one, at least $J-2$ rows have different endpoints since a nonidentity projective transformation fixes at most two lines. Each such row must have base support containing a cycle. Indeed on a forest the signed transports can be trivialized and the chain is forced to be the unique lift from the given initial coordinate. Thus each such row has at least $g$ active base edges, precisely $b$ of odd parity, giving
$$
 Q\ge\alpha b+\beta\varphi[(1-2/J)(2g-b)+(2/J)b]>6.
$$

For the canonical terminal sheet, if $M=M^0$ we have identical records, genuine adjacency or $Q\ge b$ on the simple path, as required. Otherwise every row of $D'=M-M^0$ is a signed cycle and
$$
 J^{-1}\|P_\rho M\|_{\mathrm F}^2\ge J^{-1}\|M\|_{\mathrm F}^2-rb
$$
by the canonical estimate, since the discarded gradient is unchanged. If at least $J/2$ rows of $D'$ are nonzero, each such row of $M$ has squared norm at least $2g-b$ by the forest observation, the rest at least $b$. This gives $Q\ge\alpha b+\beta(g-rb)>6$.

Otherwise choose a nonzero row of $D'$. Its support contains at least $g$ base edges. On each of these the polynomial argument gives squared norm at least $J/2+1$. Adding the canonical path leaves that bound on nonpath edges and at least $J/2$ on path edges, as at most one coordinate is canceled or a large entry retains magnitude at least $q-1$. The other $J-1$ rows of $M$ have squared norm at least $b$. Thus
$$
 Q\ge \alpha b+\beta[g(1/2+1/J)+(1-2/J-r)b]>6.
$$
These affine bounds on $[0,g]$ follow by checking endpoints. The sufficient inequalities are $2\alpha g>6$ and
$$
 (\alpha+\beta\varphi)g,\quad 2\beta\varphi(1-2/J)g,\quad
 \beta g(1/2+1/J),\quad [\alpha+\beta(1-r)]g>6 .
$$
The script checks the last four with $\alpha$ replaced by $1/4$ and $\beta$ evaluated at the lower bound for $N$. The first uses $\alpha>1/4$.

## Placement

Apply Section 7 of congruence.md with the normalized color indicators supported only on the scalar coordinates and divided by $\sqrt{\tau N/2}$. The normalization here incorporates the correction from the second review. Use $P$ for the mixed cycle projection. For the unit color indicator $b_i$ in that metric,
$$
 \langle c,b_i\rangle=\sqrt{2\tau/N}\,w_i,\qquad Ac=r_0\sqrt{N/(2\tau)}P_Uc .
$$
Here $w_i$ is the total scalar record of color $i$. Consequently the factor $qN$ in the formulas for $A$ and $\eta$ in Section 7 is replaced by $N/\tau$. Explicitly,
$$
 \eta^2=\frac{4\tau}{N+\tau/(n-1)},\qquad s^2=\frac1{2-\eta^2}.
$$
Indeed $P_U c/\ell=\eta Ac$. The matched bond has squared norm $s^2(1-\eta^2/2)+1/2=1$. Every difference except a genuine canonical simple path has $Q>6$ or is zero. For the canonical paths the required bound $Q\ge b$ holds and the scalar chain is exactly the simple path. Hence all the distance estimates there remain valid, with exact minima $\sqrt{n/(n-1)}$ overall among nonedges and $\sqrt3$ across blocks among nonedges. The linear transformation remains positive, invertible and equivariant on the full period span, preserving the transitivity and full-rank conclusions.
