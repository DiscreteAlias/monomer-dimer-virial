# Six-dimensional spectral certificates

Use pages 3–10 of Dimensions.tex for the two contact graphs, the thermodynamic definitions and the underlying comparison. This note proves the implementation details in returns.py and winding.py. Both degrees are realized separately in six dimensions. The four-dimensional degree-four result uses a different, sharper certificate in the two sibling directories dim26_analytic and dim26_secondopinion.

## From center steps to count tables

Let $k=2n$ be the center degree. A step forward adds one to the chosen color count, and a backward step subtracts one. In both cases with a minimum-dimensional simplex representation, and in the lifted triangle representation, we quotient out by $p=(1,\ldots,1,-1,\ldots,-1)$. Set the first count to zero by subtracting its multiple of $p$. This normalization is linear and therefore can be performed on each step. The total count already gives the side. Uniqueness follows from the two half-sum relations for regular simplices. In the triangle lift also store the layer $x$ and the two integral coordinates of $y$ in the basis $(1,\omega)$. At a backward $A$ step the black layer is one less than the current layer. The three increments in $E$ are encoded as $(1,0),(0,1),(-1,-1)$. Reversing the orientation reverses the increment and the sign is opposite for $B$. These operations are exactly the moves in the graph on page 4.

The two spectral runs use the cases named **hex** for $n=3$ and **min** for $n=4$. In each case we only need up to eight steps. The packed integer is a sum of position weights times $64^j$. Before normalization each coordinate has absolute value at most the number of steps. After normalization each has absolute value at most twice this number. Two distinct states of this size have a nonzero coordinate difference of absolute value less than 64 at the first differing position. Reduction modulo 64 after dividing out lower positions proves that packing is injective. Separate layer data is part of the key. The additional comparisons printed by returns.py are exploratory cases and are unnecessary for the six-dimensional conclusions.

For center adjacency $B$, the nonbacktracking kernels are $D_0=I,D_1=B,D_2=B^2-kI$, with $D_j=BD_{j-1}-(k-1)D_{j-2}$ for $j\ge3$. Extending a shorter walk counts all paths except immediate reversals after subtraction. After an initial reversal a prescribed remaining nonempty path forbids one initial choice at the join. This explains the change from $k$ to $k-1$. Each computed layer is checked for positivity and total $k(k-1)^{j-1}$.

Put $C_j=\|D_je_o\|^2$, with $o$ a center. This counts pairs of nonbacktracking paths with common start and end. Equal paths give $k(k-1)^{j-1}$. For unequal paths strip their maximal common final segment of length $i$. The remaining pair gives a closed nonbacktracking walk of length $2j-2i$, with no condition across the seam at $o$. For $i>0$ there are $(k-2)(k-1)^{i-1}$ ways to add the segment back. By symmetry the count for a specified first edge is the total divided by $k$. Thus the triangular recurrence for the closed counts $N_{2j}$ per first edge is
$$
 C_j/k=(k-1)^{j-1}+N_{2j}+
 \sum_{i=1}^{j-1}(k-2)(k-1)^{i-1}N_{2j-2i}.
$$
These counts may overestimate the first repeats, which is permitted. The symmetries on pages 3–5 are transitive on the outgoing half-edges at a center.

For $b=\max(o,s)$ in the notation of page 8, the short sum is $\sum_{j=3}^{h} N_{2j} b^{2j-1}$. Two and four steps give zero. At length $2h+2i$ with $i>0$, ignoring the joins gives the upper bound $\langle D_he_o,D_{2i}D_he_o\rangle$ before dividing by $k$. The middle operator has norm at most its common row sum by symmetry and Cauchy–Schwarz. Hence add
$$
 \frac{C_h b^{2h-1}}{k-1}\frac{((k-1)b)^2}{1-((k-1)b)^2}.
$$
The program stores $C_h/k$ and multiplies back by $k$ here. Horner evaluation in $b^2$ followed by multiplication by $b^5$ implements the sum. The strict bound $(k-1)b<1$ is checked locally.

## Resolvent estimates with integer verification

Let $Q=10^{12}$ and $\epsilon=10^{-9}$. Every disk has integral coordinates and radius in units of $1/Q$. All positive products, divisions and square roots used for upper bounds round up. Complex disk multiplication floors the two center coordinates and increases the radius by two units to cover both rounding errors in addition to the three ordinary error terms. Additions are exact. Floating point supplies proposed rational centers only.

For each parameter disk $|\lambda-\lambda_0|\le d$, $\eta_0=\Im\lambda_0$, the program approximates the root ratio $G$, bridge ratio $h$ and internal ratios $b_j$ of the reference tree. At every vertex type with proposal $v$, the inequalities
$$
 \Im v<0,\qquad |D_v|<\epsilon,\qquad
 D_v=\frac1v+\sum_{\text{children}}v_{\rm child}-\lambda_0
$$
are checked after clearing denominators with integers, with the actual child multiplicities. This residual test does not rely on convergence of the numerical iteration or a choice among algebraic roots.

For any such type as the initial vertex, give the descendant tree a vector $f$ with initial value $v$ and successive ratios the child proposals. At each vertex,
$$
 -\Im v=|v|^2\big(\eta_0+\Im D_v+\sum_{\rm child}(-\Im v_{\rm child})\big).
$$
Iterating through finite depths and dropping the nonnegative boundary term gives $\|f\|^2\le(-\Im v)/(\eta_0-\epsilon)$. Thus the infinite vector is square summable and $(\lambda_0 I-A+\mathrm{diag}(D))f=e_0$. Let $r=(\lambda I-A)f-e_0$. Then $\|r\|\le(d+\epsilon)\|f\|$. As in the bilinear identity on page 7,
$$
 |G_{\rm true}-v|
 \le (d+\epsilon)\left(1+\frac{d+\epsilon}{\eta_0-d}\right)
       \frac{-\Im v}{\eta_0-\epsilon}
 \le\frac{(d+\epsilon)(-\Im v)}{\eta_0-d-2\epsilon}.
$$
All denominators are positive and the last bound follows by cross multiplication. This is the returned disk for the corresponding diagonal Green function.


## From the reference tree to the actual one

At the first bridge that would repeat a center, the comparison on page 7 accounts for the entire omitted subtree using the norm bound on the actual resolvent. An available child can have $k'$ internal children with $0\le k'\le n$. Each can have at most $n$ children, so $t\le nk'$. Increasing $t$ to this upper bound in both terms costs at most the increase in the nonnegative term, by the triangle inequality. The unavailable child has its own bound. For the circles we take the maximum of $|c_u|+v_u$ over these possibilities. The interval for $1/(2\eta)$ is obtained by taking both endpoint reciprocals with outward rounding.

On the vertical access segments use $\alpha=\beta=0$. The parent residual is then $h$ times its amplitude, and any present child has residual minus that amplitude. The direct resolvent bound gives $|h|+(1+|h|^2)/\eta$ as an upper bound for the local factor. This works for missing children too. Sum the squared amplitude weights as on page 8. In particular $A=|h|^2 Z<1$ is checked and the full prefix bound is $|G_T|^2(1+Z)/(1-A)$. Each suffix has one fewer intermediate block than bridge steps. Multiplying by $|\lambda|$ yields the final density error $E$.

## Circles, winding and access

In both cases use $\lambda=c+(3/50)u$ with $|u|=1$ traversed counterclockwise. Decimal inputs are exact.

| $n$ | $c$ | $p_*$ | $\gamma$ | $\alpha$ | $\beta$ |
|---|---|---|---|---|---|
| 3 | $2.304846+.159094i$ | $.3463+.8914i$ | $.42+.91i$ | $.38-.11i$ | $.074-.107i$ |
| 4 | $2.881293+.211385i$ | $.1685+.8977i$ | $.25+.97i$ | $.35-.14i$ | $.064-.058i$ |

The first quarter circle has parametrization $u=(1-t^2+2it)/(1+t^2)$ for $0\le t\le1$ and derivative of modulus at most two. Split it into 2,048 equal parameter intervals. Each image lies within $1/2048$ of its midpoint image, plus two rounding units for the center. Rotations by powers of $i$ cover the full boundary. For every such piece the certificate bounds $|g_T|+E$ from above and the following expression from below,
$$
 \Re\big((g_T-p_*)\overline{\gamma u^2}\big)-E|\gamma u^2|.
$$
Positivity makes straight interpolation between $g_X-p_*$ and $\gamma u^2$ avoid zero, proving winding two.

| $n$ | Lower bound on scalar product | Upper bound on boundary density modulus | Access pieces | Access modulus bound through height 8 |
|---|---:|---:|---:|---:|
| 3 | 0.002515768959 | 0.965492997009 | 470 | 0.949456654793 |
| 4 | 0.006607896163 | 0.922701342442 | 442 | 0.911168996007 |

The access disks cover consecutive adjoining vertical intervals, beginning at the uppermost point of each circle. For $\Im\lambda\ge8$, writing $g_X=-\int t/(\lambda-t)\,d\mu(t)$ for the unsquared spectral measure gives $|g_X|\le2\sqrt n/8$. This proves connection to infinity within the required density disk. The injectivity, analytic continuation and positive-axis argument are given on page 10. Thus the virial radii are strictly below 0.97 and 0.94, respectively, and both sign parts of both series have the stated exponential rates. The theorem requires no expansion through any specified finite order in these small examples.

