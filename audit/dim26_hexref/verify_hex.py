"""Exact finite checks for the six-dimensional two-triangle lift."""
from fractions import Fraction as F
from itertools import product, permutations
from math import sqrt
assert __debug__
I=range(3)
sides=range(2)
colors=tuple(product(sides,I))
A0=(0,0)
Z,U,W=(0,0),(1,0),(0,1)
roots=U,W,(-1,-1)
n=(1,-1)

def add(u,v): return (u[0]+v[0],u[1]+v[1])
def scale(t,u): return (t*u[0],t*u[1])
def sub(u,v): return add(u,scale(-1,v))
def mul(u,v): return (u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0]-u[1]*v[1])
def turn(u,i): return mul(u,roots[i%3])
def bar(u): return (u[0]-u[1],-u[1])
def real2(u): return 2*u[0]-u[1]
def norm(u): return u[0]*u[0]-u[0]*u[1]+u[1]*u[1]
def residue(u): return tuple(a%3 for a in u)
def modn(u): return (u[0]+u[1])%3
def plus(u,v): return tuple(map(add,u,v))
def minus(u,v): return tuple(map(sub,u,v))
def times(t,u): return tuple(scale(t,q) for q in u)
def lengths(u): return sum(map(norm,u))
def herm(u,v):
    t=Z
    for a,b in zip(u,v): t=add(t,mul(bar(a),b))
    return t

def f(z1,z2,s):
    x=modn(z1)
    return residue(sub(sub(z1,z2),scale(x*x-s*x,n)))
def ok(u,s):
    a,b,y=u
    return (modn(a)+modn(b)-s)%3==0 and residue(y)==f(a,b,s)
def edge(x,label):
    r,i=label
    a=roots[i]
    return (Z if r else a,a if r else Z,scale(1-2*r,turn(a,x)))
def blackshift(u,t):
    return plus(t,(u[0],u[1],turn(u[2],modn(t[0]))))
def rot(u): return tuple(turn(a,1) for a in u)
def swap(u): return bar(u[1]),bar(u[0]),scale(-1,bar(u[2]))
def inv(u,h):
    return tuple(scale(-1,turn(bar(a),i)) for a,i in zip(u,(1-h,-h,0)))
def relabel(h,L): return (L[0],(1-L[0]-h-L[1])%3)

def lift_tests():
    E3=tuple(product(I,I))
    states=[[(a,b,f(a,b,s)) for a,b in product(E3,E3)
               if (modn(a)+modn(b)-s)%3==0] for s in sides]
    assert list(map(len,states))==[27,27]
    for s in sides:
        for t in states[s]:
            x=modn(t[0])
            assert ok(t,s) and ok(rot(t),s) and ok(swap(t),s)
            for v in states[0]: assert ok(blackshift(t,v),s)
            for v in states[1]: assert ok(plus(v,inv(t,modn(v[0]))),1-s)
            for L in colors:
                h=(x-s*(1-L[0]))%3
                u=plus(t,times(1-2*s,edge(h,L)))
                assert ok(u,1-s)
                assert modn(u[0])==(x+(1-2*s)*(1-L[0]))%3
    for x in I:
        assert len(set(edge(x,L) for L in colors))==6
        assert len(set(edge(x-1+L[0],L) for L in colors))==6
        periods=set()
        for i,j in permutations(I,2):
            for k in I:
                word=((0,i),(1,k),(0,j))*2
                a=(Z,Z,Z)
                for t,L in enumerate(word):
                    s=t%2
                    h=x+modn(a[0])-s*(1-L[0])
                    a=plus(a,times(1-2*s,edge(h,L)))
                assert a==(Z,Z,turn(mul(n,sub(roots[i],roots[j])),x))
                periods.add(a[2])
        assert periods=={scale(3*t,q) for t in (-1,1) for q in roots}
        for r,i in colors:
            L=r,i
            u=edge(x,L)
            assert rot(u)==edge(x,(r,(i+1)%3))
            assert swap(u)==edge(-x,(1-r,(-i)%3))
            for h in I:
                assert (u[0],u[1],turn(u[2],h))==edge(x+h,L)
                assert times(-1,inv(u,h))==edge(h-x-(1-r),relabel(h,L))
    print('Residues, edge symmetries and period-generating words verified.')

def port(s,x,label):
    k,i=label
    if k==0:
        u=(scale(c,U),scale(d,roots[-s]),scale(e,roots[(x-s)%3]))
    else:
        u=(scale(d,roots[s]),scale(c,U),scale(-e,roots[x%3]))
    return times(1-2*s,tuple(turn(a,i) for a in u))

def port_tests():
    for s,x in product(sides,I):
        A,B=port(s,x,(0,0)),port(s,x,(1,0))
        assert lengths(A)==lengths(B)==1 and herm(A,B)==Z
        for L in colors:
            u=port(s,x,L)
            assert lengths(u)==1
            assert lengths(u[:2])==1-e*e and norm(u[2])==e*e
            for M in colors:
                assert lengths(minus(u,port(s,x,M)))==(0 if L==M else 3 if L[0]==M[0] else 2)
            assert rot(u)==port(s,x,(L[0],(L[1]+1)%3))
            assert swap(u)==port(s,s-x,(1-L[0],(-L[1])%3))
            for h in I:
                assert (u[0],u[1],turn(u[2],h))==port(s,x+h,L)
                assert inv(u,h)==port(1-s,h-x,relabel(h,L))
    print('Orthonormal columns, port distances and symmetries verified for e =',e)

def dist_tests():
    r=F(3,5)
    b2=2-r*r-d*d
    Y=2*e+r
    def positive(q):
        # Exact sign of a+b*sqrt(b2)
        a,b=q
        if b==0: return a>0
        if b<0: return a>0 and a*a>b2*b*b
        return a>=0 or b2*b*b>a*a
    assert c+d==1 and 2*c*d==e*e and c*c+d*d+e*e==1
    assert b2>(F(3219,1000)-2*c)**2
    assert F(1414,1000)**2<2 and 1-e*e<F(971,1000)**2
    ceiling=F(661,100)
    assert (F(3219,1000)*F(1414,1000)-2*F(971,1000))**2>ceiling
    assert (3*Y-2*e)**2>ceiling
    assert (3*Y-r)**2>ceiling
    assert (F(3219,1000)-1)**2+(2*Y-2*e)**2>ceiling
    opt=(4-d*d-e*e+r*e,2*c+d)
    assert positive(sub(opt,(F(66,10),0))) and positive(sub((ceiling,0),opt))
    minimizers=[]
    for L,M in product(colors,colors):
        delta=plus((scale(2*c,U),Z,scale(Y,U)),minus(port(1,1,M),port(0,0,L)))
        D=(lengths(delta)+b2,real2(delta[0]))
        if L==M==A0:
            assert D==(2,0)
            assert delta==(Z,scale(d,W),scale(r,U))
        elif D==opt: minimizers.append((L,M))
        else: assert positive(sub(D,opt))
    assert len(minimizers)==2
    print('All infinite distance bounds and 36 adjacent pairs verified.')
    print('Closest nonmatching pairs around a directed A0 edge:',minimizers)
    print('Exact interblock nonedge minimum squared = (%s + %s sqrt(%s))/2'%(*opt,b2))
    print('Approximate minimum distance:',sqrt((opt[0]+opt[1]*sqrt(b2))/2))
    assert 0<F(9,16)<F(16,25)-F(1,33**2)
    assert 2*(F(1,4)-F(5,66)-F(4,33))>F(1,33**2)
    v,w=F(14,165),F(2,5)
    assert [j*3025 for j in [9*v*v+6*v*w,12*v+6*w,-1]]==[812,10340,-3025]
    print('Path coefficients and algebraic threshold verified.')

def equal_tests():
    lo,hi=F(68,100),F(69,100)
    assert c+d==1 and 2*c*d==e*e and c*c+d*d+e*e==1
    assert (lo+4*e)**2 < 4*(e*e+F(1,3)) < (hi+4*e)**2
    p=F(16,5)
    assert 2-hi**2-d*d>(p-2*c)**2
    assert (3*lo+4*e)**2>6
    assert (p-1)**2+(c-d)**2+lo**2>6
    assert (p*F(1414,1000)-2)**2>6
    # (3Y-r)^2-r^2-4 = 3*((r+4e)^2-4(e^2+1/3)).
    assert (4-1,24*e,36*e*e-4)==(3,3*8*e,3*(16*e*e-4*(e*e+F(1,3))))
    print('Explicit exact square-root-three parameters verified.')

if __name__=='__main__':
    lift_tests()
    c,d,e=F(128,129),F(1,129),F(16,129)
    port_tests()
    equal_tests()
    c,d,e=F(32,33),F(1,33),F(8,33)
    port_tests()
    dist_tests()
