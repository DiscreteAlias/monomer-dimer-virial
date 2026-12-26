"""Exact check of the block-tree calculation. Run with Python 3.10+.

All predicates, coefficients, inequalities and bounds use integers or Fraction.
Only console summaries of already checked quantities use floating point.
No third-party packages, data files or network are required.
"""
from fractions import Fraction as Q
from math import comb, factorial

def check(truth):
    if not truth:
        raise ArithmeticError("Certificate inequality or exact identity failed")

def times(a, b, count):
    """First count coefficients of a product in Z[[x]]."""
    return [sum(a[i]*b[k-i] for i in range(max(0,k+1-len(b)), min(k+1,len(a))))
            for k in range(count)]

def divide(a, b, count):
    """First count coefficients of a quotient with b[0]=1."""
    check(b[0] == 1)
    c = []
    for k in range(count):
        c.append((a[k] if k<len(a) else 0)
                 - sum(b[i]*c[k-i] for i in range(1, min(len(b),k+1))))
    return c

def density(D, N):
    """Return p[0], ..., p[N] in z via block decimation and reversion."""
    n = D-1
    F = [comb(n,k)**2*factorial(k) for k in range(n+1)]
    G = [comb(n-1,k)*comb(n,k)*factorial(k) for k in range(n)]
    g = divide(G, F, N+1)
    g2 = times(g, g, N)
    B = [0]
    for k in range(1,N+1):
        B.append(g2[k-1] + sum(B[i]*B[k-i] for i in range(1,k)))
    q = [g[i]-B[i] for i in range(N+1)]
    phi = divide(times(q,q,N), g2, N)
    power, p = [1], [0]
    for k in range(1,N+1):
        power = times(power, phi, N)
        numerator = -sum(i*q[i]*power[k-i] for i in range(1,k+1))
        check(numerator % k == 0)
        p.append(numerator//k)
    check(p[:4] == [0,D,-D*(2*D-1),D*(5*D*D-6*D+2)])
    return p

def coefficients(D, p):
    """Lagrange inversion at z = D*t to keep the powers integral."""
    N = len(p)-1
    denominator = [1] + [p[i+1]*D**(i-1) for i in range(1,N)]
    psi = divide([1], denominator, N)
    power = [1]
    m, a = [Q(0)], [None,None]
    for k in range(1,N+1):
        if k > 1:
            power = times(power,psi,N)
        m.append(Q(power[k-1],2*k*D**(2*k-2)))
        if k > 1:
            a.append((Q(1,k)-m[k])/(k-1))
    check(m[1:4] == [Q(1,2),Q(2*D-1,4*D),Q(2*D*D-1,6*D*D)])
    check(a[2:4] == [Q(1,4*D),Q(1,12*D*D)])
    return m, a

def transform(n, p):
    """S[j] = n^j [w^j]p(w/(n(1-w)^2))."""
    S = [0]
    for j in range(1,len(p)):
        S.append(sum(comb(j+i-1,j-i)*p[i]*n**(j-i) for i in range(1,j+1)))
        check(abs(S[-1]) <= 4*j*n**j)
    return S

def falling(i,k):
    return factorial(i)//factorial(i-k)

def at_segment(S, n, d, c, scale):
    """Represent T^(d)(c*t) as (Re(t)+i*Im(t))/den with integer arrays.

    T(w) = sum S[j]*(w/n)^j and c=(c[0]+i*c[1])/scale.
    """
    N = len(S)-1
    x,y = c
    re, im = [], []
    u,v = 1,0
    base = n*scale
    for j in range(d,N+1):
        a = falling(j,d)*S[j]*base**(N-j)
        re.append(a*u)
        im.append(a*v)
        u,v = u*x-v*y, u*y+v*x
    return re, im, n**d*base**(N-d)

def squared_norm(arrays):
    re,im,den = arrays
    return Q(sum(re)**2+sum(im)**2,den**2)

def bernstein_extrema(arrays):
    """Exact range bounds for |sum (re[k]+i im[k])*t^k/den|^2 on [0,1]."""
    re,im,den = arrays
    L = 2*(len(re)-1)
    a = times(re,re,L+1)
    b = times(im,im,L+1)
    f = [(a[k]+b[k])*factorial(L-k) for k in range(L+1)]
    nums = []
    for j in range(L+1):
        # sum_{k=0}^j (j)_k f[k], with falling factorials.
        v = f[j]
        for k in range(j-1,-1,-1):
            v = f[k]+(j-k)*v
        nums.append(v)
    common = factorial(L)*den**2
    check(nums[-1] == factorial(L)*(sum(re)**2 + sum(im)**2))
    return Q(min(nums),common), Q(max(nums),common)

def tail(N, r, d):
    """Geometric majorant for derivatives of order d=0 or 1."""
    check(d in (0,1))
    L = N+1
    ratio = r*Q(L+1,L)**(1+d)
    check(0 < ratio < 1)
    return 4*L**(1+d)*r**(L-d)/(1-ratio)

def certify(D, S):
    n,N = D-1,len(S)-1
    if D == 4:
        c = 10431531,87828538
        max_T = Q('0.951800')
        targets = {180:Q('0.95181'),150:Q('0.95191')}
    else:
        check(D==5)
        c = -2730439,85876126
        max_T = Q('0.913381')
        targets = {180:Q('0.91339'),150:Q('0.91350')}
    scale = 10**8
    # (r, h, E0, E1, b, bound on HL mass at zero)
    if N==180:
        r,h,E0,E1,b,f0 = map(Q,['.885','.0001','.000002','.0004','.001','.005'])
    else:
        check(N==150)
        r,h,E0,E1,b,f0 = map(Q,['.887','.002','.000078','.014','.020','.006'])
    check(Q(c[0]**2+c[1]**2,scale**2) < (r-h)**2)
    check(c[1]>scale*h and r<1)
    e0,e1 = tail(N,r,0),tail(N,r,1)
    check(e0 < E0 and e1 < E1 and E1 < b)
    # Center and path estimates for the degree-N polynomial T.
    center = at_segment(S,n,0,c,scale)
    x,y,den = center
    check(Q(sum(y),den)>Q('.88'))
    cp = squared_norm(at_segment(S,n,1,c,scale))
    cpp = squared_norm(at_segment(S,n,2,c,scale))
    eps = Q('.000001')
    check(cp < eps**2 and 11**2 < cpp < 13**2)
    major3 = sum(falling(j,3)*abs(S[j])*r**(j-3)/n**j for j in range(3,N+1))
    check(major3 < 800)
    _,radial_upper2 = bernstein_extrema(center)
    check(radial_upper2 < max_T**2)
    # The radial segment stops at (1-h)c, strictly inside the disk.
    t = 1-h
    cut = tuple(z*t.numerator for z in c)
    radial_lower2,_ = bernstein_extrema(at_segment(S,n,1,cut,scale*t.denominator))
    check(radial_lower2 > b**2)
    # Rouche and Taylor inequalities on the disk.
    check(E1+eps+400*h*h < 11*h)
    displacement = E0+eps*h+Q(13,2)*h**2+Q(800,6)*h**3
    check(max_T+displacement < targets[N])
    # Fejer test for the real positive branch.
    fejer = 1-sum(Q((N+1-j)**2*S[j],(N+1)**2*n**j) for j in range(1,N+1))
    check(0 <= fejer < f0 and targets[N] < 1-f0)
    print(f'  N={N}  strict radius bound {float(targets[N]):.5f}')
    print(f'    T(c) = {float(Q(sum(x),den)):.11f} + {float(Q(sum(y),den)):.11f}i')
    print(f'    Bernstein max |T|^2 {float(radial_upper2):.12g}, min |T\'|^2 {float(radial_lower2):.12g}')
    print(f'    |T\'(c)| {float(cp)**.5:.6g}, |T\'\'(c)| {float(cpp)**.5:.8g}, third majorant {float(major3):.8g}')
    print(f'    tails {float(e0):.8g}, {float(e1):.8g}; Fejer integral {float(fejer):.9g}')

def main():
    for D, first_m, first_a in [(4,83,55),(5,45,25)]:
        p = density(D,180)
        m,a = coefficients(D,p)
        print('D =',D)
        for name,seq,k in [('m',m,first_m),('a',a,first_a)]:
            check(all(u>0 for u in seq[2:k]) and seq[k]<0)
            print(f'  first negative {name}[{k}] = {seq[k]}  ({float(seq[k]):.12g})')
        S = transform(D-1,p)
        certify(D,S)
        certify(D,S[:151])
    print('All exact checks passed.')

if __name__ == '__main__':
    main()
