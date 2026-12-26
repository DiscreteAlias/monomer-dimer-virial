# Referee check of the pressure and finite differences

I found no fatal flaw. I read and replayed the three original checks and the two revised lead scripts. Their logs matched. The accompanying `independent.py` uses only standard Python arithmetic. It reproduces the four exact witnesses, the four access certificates and the finite signs. This is a separate implementation within the investigation. It shares the block model, parameter choices and witness orders.

## Supply the canonical entropy argument

The original defines entropy by Legendre transform. To identify the coefficients with those of fixed-size matching counts, insert the following argument. Write $p_\infty=\lim_{z\to\infty}p(z)$. For $2i_j/v_j\to q\in(0,p_\infty)$ put
$$
F_j(t)=v_j^{-1}\log Z_j(e^t)-i_jt/v_j.
$$
Its derivative is $(p_j(e^t)-2i_j/v_j)/2$. Choose $t_-<\log z(q)<t_+$. Derivative convergence and convexity eventually confine every minimum to $[t_-,t_+]$ and ensure feasibility. The bounded slopes give uniform convergence there. The matching counts are log-concave by real-rootedness, so at $e^t=M_{i_j-1}/M_{i_j}$ the $i_j$ term is a mode. Therefore
$$
0\le\inf_t F_j(t)-v_j^{-1}\log M_{i_j}\le v_j^{-1}\log(v_j+1).
$$
This proves the desired equality for interior densities, including along growing free boxes by local convergence. No endpoint assertion is needed. Differentiation gives $\lambda'=-\tfrac12\log z$, hence $m_k=1/k-(k-1)a_k$.

## Obstruction and perturbation

The accessible component suffices. The derivative on the activity side at the critical point is $g(u)(1+u)/(2u(1-u))\ne0$ by the positive imaginary part of the density. Global injectivity and dominance of that particular critical value are unnecessary. Positive-axis continuation past the radius and Pringsheim force equal radii for both sign parts. State growth as limsup.

The angular remainder has the required boundary term $(h_N-c_N)u^{N+1}/(1+u)$. The exceptional roots can be compared directly with $P$, costing $10\epsilon$ and $228\epsilon$. The access path ratio $|u|/\Im u$ is constant on the nonzero segment. On the disk, both $|u|$ and $|1-u|$ exceed $.85$. With $h_0=1$ the Fejér bounds round upward to .0155874126 and .0165589723. Thus $p_\infty>\rho$ even without perfect matchings.

For an independent test, write $h=1-1/s$, $R=B/F$ in the original block notation. Then $h=R(x)(x+h^2)$, $p=1-R(x)(1-h)$, $z=x/(1-h)^2$. I solved for $x$ as a series in $p/D^2$, computed activity coefficients separately by Lagrange inversion and integrated Chebyshev polynomials against their moments. For $Q(t)=|P(tw)|^2$, all four tests give $Q'(t)=t[Q'(1)+(1-t)B_1(t)]$ with $B_1>2$ by summing negative coefficients. Integration gives $Q(t)\le Q(1)+3Q'(1)^2/4$. The independent log uses slightly tighter unrounded denominator bounds in the angular remainder.

## Finite quotients

The original leading factors $2k(k-2)!m_k$ and $2k!a_k$ are correct for $t=1/L$ with $2L$ vertices. I independently expanded $i!D^{-i}[z^i]\sum_j t^{i-j} f(z)^j/j!$ through each needed $i$, then took log derivatives and forward differences. Both signs hold as claimed through their first negative orders for all starts 0 through 7. The lead script's row estimate follows by bounding each nonconstant summand by $4^{\ell+1}(90\cdot10^{-6})^\ell$ times the previous norm bound. Both logs are bounded by one. The Cauchy remainder after division by $t^{k-1}$ is at most $2^{k+1}10^{906}t^{152-k}/(1-10^6t)<10^{-410}$ for $k\le83$, $0<t\le10^{-20}$. The finite tail test drops a factor $(k-1)/j\le1$ safely.

Require exact model balls at every root for these explicit finite signs. One such ball already supplies the size bound by branching at least $2n-1$ ways every three steps. The exceptional-root theorem alone does not furnish the finite witnesses.
