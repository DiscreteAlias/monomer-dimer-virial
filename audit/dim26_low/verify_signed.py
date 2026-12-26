"""Exact checks for signed.md."""
from fractions import Fraction as F
from math import isqrt
for a,q,h5,h7 in [(9,4789,17,14),(16,63233689,29,29)]:
    assert q%4==1 and all(q%d for d in range(2,isqrt(q)+1))
    J=q+1
    C=3*2**(3*a-3)*(1+J**2//2)
    print("a,q,C",a,q,f"{C:,}")
    for p,H in [(5,h5),(7,h7)]:
        assert pow(p,(q-1)//2,q)==1 and J>2*180
        m=3*2**(2*a-4)
        assert p**H<=m*q*q
        for s in (2,4):
            u=2**(2*a-s)
            hits=[]
            for L in range(1,H+1):
                b=p**L
                for start in (q*q,b*pow(u,-1,q*q)%(q*q)):
                    c=start
                    while c*u<b:
                        if start!=q*q: hits.append((L,c*b%8))
                        assert s==4 and c*b%8!=3
                        c+=q*q
            print("  prime, exponent offset, candidates",p,s,hits)
        l=0
        while p**(l+1)<=m:l+=1
        g=2*l+2
        n=(p+1)//2
        N=1000 if p==5 else 20000
        assert 1+(p+1)*sum(p**i for i in range(5))>N
        r=F(1,n)
        r0=F(2*(p**l-1),(p+1)*p**l-2)
        gap=r-r0*(1+F(1,p))/2
        assert gap>0 and gap**2>=g*(r-r0)
        phi=1-2*(r+q*(r-r0))
        alpha=F(1,4)
        beta=F(3,4)/(1-r+F(1,4*n*N))
        assert 2*alpha*g>=6
        bounds=[(alpha+beta*phi)*g, 2*beta*phi*(1-F(2,J))*g,
                beta*g*(F(1,2)+F(1,J)), (alpha+beta*(1-r))*g]
        assert min(bounds)>6
        print("  p,g,phi,bounds",p,g,float(phi),[float(x) for x in bounds])
