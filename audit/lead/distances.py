"""Verify scalar inequalities for the two-coset and tilted constructions."""
from fractions import Fraction as F
def radicals(x,k):
    # unit number sqrt(x), enclosure k digits
    from math import isqrt
    m=10**k
    a=F(isqrt(int(x*m*m)),m)
    assert a*a<=x<(a+F(1,m))**2
    return a,a+F(1,m)
def check():
    t,T=radicals(F(2),8)
    u,U=radicals(F(3),8)
    v,V=radicals(F(6),8)
    # At the shear endpoint cos(theta)=(sqrt(6)+sqrt(2))/4 and
    # sin(theta)=(sqrt(6)-sqrt(2))/4.
    p=t+(v+t)/4
    s=(V-t)/4
    S=(v-T)/4
    assert p>2
    assert p-s>U
    assert 3**2> (U+V/2)**2 # same coset
    assert F(9,2)*F(7,3)>(U+T)**2
    assert 2*(p*p+S*S-(T+1)*s)>(U+T)**2
    assert (p-1/t)**2+F(1,2)+F(1,2)>3
    print('Shear and radial bounds passed in dimensions 4 and 6.')
    c,d,e=F(128,129),F(1,129),F(16,129)
    assert c+d==1 and 2*c*d==e*e and c*c+d*d+e*e==1
    r,R=F(68,100),F(69,100)
    assert (r+4*e)**2<4*(e*e+F(1,3))<(R+4*e)**2
    p=F(16,5)
    assert 0<p-2*c and (p-2*c)**2<2-R*R-d*d
    assert p*t-2>V and 3*(r+2*e)-2*e>V
    assert p-2*d>V and p-c/2>V
    assert (p-1)**2+(c-d)**2+r*r>6
    # 2-r^2+(2r+6e)^2-6=3((r+4e)^2-4(e^2+1/3)).
    assert (3,24*e,36*e*e-4)==(3,3*8*e,3*(16*e*e-4*(e*e+F(1,3))))
    print('Six-dimensional tilt bounds passed. Equality at the neighboring translate.')
    # Translations modulo 3 in the Eisenstein lattice. Verify both color rules.
    # omega^2=-1-omega, pi=1-omega.
    def residue(a,b,x,t):
        v=x*x-t*x
        return (a[0]-b[0]-v)%3,(a[1]-b[1]+v)%3
    from itertools import product
    from math import prod
    units=[(1,0),(0,1),(-1,-1)]
    total=0
    for a0,a1,b0,b1 in product(range(3),repeat=4):
        x=(a0+a1)%3
        if (x+b0+b1)%3: continue
        a,b=(a0,a1),(b0,b1)
        y=residue(a,b,x,0)
        for side,i in product(range(2),range(3)):
            A,B=list(a),list(b)
            w=[A,B][side]
            for h in range(2): w[h]+=units[i][h]
            z=tuple((y[h]+(-1)**side*units[(x+i)%3][h])%3 for h in range(2))
            assert z==residue(A,B,x+(side==0),1)
            total+=1
    print(total,'residue transitions verified.')
if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions.')
    check()
