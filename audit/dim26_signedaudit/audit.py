"""Independent exact checks. Run by python3 without -O. No external dependencies."""
from fractions import Fraction as Q
from math import isqrt

CASES = [
    (9, 4789, 577407232770048, 50, [(5, 17, 108, 14), (7, 14, 88, 12)]),
    (16, 63233689, 211027043999967334310709559296, 98, [(5, 29, 180, 26), (7, 29, 180, 22)]),
]
tau = Q(1,4)
for a, q, C, size, cases in CASES:
    assert q > 100 and q % 4 == 1 and all(q % i for i in range(3, isqrt(q)+1, 2))
    J = q+1
    D = 2*(J//2)**2
    assert C == 6*2**(3*a-4)*(1+D) < 2**size
    print('a',a,'q',q,'D',D,'C',C)
    for p, H, R, g in cases:
        n = (p+1)//2
        assert pow(p,(q-1)//2,q)==1
        assert q*q > p**4 # used for a radius-four odd-quotient tree
        assert C % ((n-1)*(1+D)*2**(3*a-4)) == 0
        assert J > 2*(R-1) and 3*(2*H+2) >= R
        L = (g-2)//2
        threshold = 3 * 4**(a-2)
        assert g == 2*L+2 and p**L <= threshold < p**(L+1)
        assert p**H <= threshold * q*q

        # Solve u*c + q^2*z = p^h using z modulo the power of two u.
        # Also include c divisible by q^2. This allows opposite local signs.
        for kappa in (False, True):
            u = 4**(a-1-int(kappa))
            candidates = []
            for h in range(1,H+1):
                b = p**h
                first = b*pow(q*q, -1, u)%u
                assert first > 0
                upper = (b-1)//(q*q)
                zvals = range(first,upper+1,u)
                zcounts = [(b-z*q*q)//u for z in zvals]
                ccounts = [i*q*q for i in range(1, (b-1)//(u*q*q)+1)]
                for c in sorted(zcounts+ccounts):
                    x = b-2*u*c
                    assert abs(x) < b and (b*b-x*x)%(q*q) == 0
                    assert (b*b-x*x)%(4*u) == 0 and kappa
                    residue = (b*b-x*x)//(4*u) % 8
                    assert residue == b*c % 8 != 3
                    candidates.append((h, 'minus' if c%(q*q)==0 else 'plus', residue))
            print(' p',p,'kappa',kappa,'(length/2, factor b+-x, residue)',candidates)

        # Independent radial calculation using series and parallel resistances.
        T = Q(0)
        for depth in range(L):
            T = (1+T)/p
        rstar = 1/(1+1/(2*T))
        r = Q(1,n)
        assert 0 < rstar < r
        rmax = J*r - (J-1)*rstar
        phi = 1 - 2*rmax
        assert phi > 0
        margin = r - rstar * Q(p+1,2*p)
        assert margin > 0 and margin*margin > g*(r-rstar)
        lower = (1000 if p==5 else 20000)
        assert lower < 1+(p+1)*(p**5-1)//(p-1)
        assert 2*(1-tau)*(1-Q(2,J)) > 4*r

        # After multiplication by ell^2, Q-6 is affine in 1/N.
        # Evaluate at both ends and at every possible integer b.
        for invN in [Q(0), Q(1,lower)]:
            ell2 = 1-r + tau*r*invN
            alpha = tau*(1-r+r*invN)/ell2
            beta = (1-tau)/ell2
            assert alpha + beta*(1-r) == 1
            assert g*(alpha+beta*phi) > 6
            minima = [Q(1000)]*4
            for b in range(g):
                val = [
                    alpha*(2*g-b)+beta*phi*b,
                    alpha*b+beta*phi*((J-2)*(2*g-b)+2*b)/J,
                    alpha*b+beta*(g-r*b),
                    alpha*b+beta*(Q(g*(J//2+1) - b + (J-1)*b,J)-r*b),
                ]
                assert all(isinstance(x, Q) for x in val)
                assert all(x > 6 for x in val[1:])
                assert val[0] > 6 or (b==0 and invN==0 and g==12 and val[0]==6)
                minima = [min(x,y) for x,y in zip(minima,val)]
            if invN:
                print('  g',g,'phi',float(phi),'minimum Q bounds at N',lower, [float(x) for x in minima])

                # Direct color projection: squared projection of a unit edge
                # to its half's contrasts is (2*tau/N)*(1-1/n).
                projected_color2 = 2*tau*invN*(1-r)
                eta2 = 4*tau*invN/(1 + tau*invN/(n-1))
                assert eta2/2 == projected_color2/ell2
                s2 = 1/(2-eta2)
                assert Q(1,2)<s2<1
                actual_bond2 = s2*(ell2-projected_color2)/ell2 + Q(1,2)
                assert actual_bond2==1
                uncorrected_s2 = 1/(2-eta2/tau**2)
                assert uncorrected_s2*(ell2-projected_color2)/ell2 + Q(1,2)>1
print('OK')
