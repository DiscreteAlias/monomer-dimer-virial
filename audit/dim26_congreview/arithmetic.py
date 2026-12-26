"""Integer-only checks of both large progressions and short-walk witnesses."""
from itertools import combinations_with_replacement,product
from math import gcd,isqrt,lcm

def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))

for hs,exps,q,power,claimed_C in (
    ((17,14),(21,21),937,52,4333598878269024),
    ((29,29),(35,42),1339567,105,25880547022836258397057295552064)):
    limit=max(5**hs[0],7**hs[1])
    assert q**4>=limit and q*q>7**7 and prime(q)
    assert not any(x**4>=limit and prime(x) for x in range(isqrt(isqrt(limit)),q))
    N=q*(q*q-1)
    C=lcm(2*N*q*q,3*N*q*q)
    assert C==claimed_C and C.bit_length()==power
    orders=[]
    print('prime',q,'N0',N,'C',C,'bits',power)
    for p,h,a in zip((5,7),hs,exps):
        assert p**h<=q**4 and p**h<=3*2**(2*a-4)
        assert q+1>2*(3*(2*h+2)-1)
        orders.append((p//2)*2**(3*a-4))
        print('p',p,'g_X >=',2*h+2,'radius >=',3*(2*h+2),'multiplier',C//(p//2*N*q*q))
    A=lcm(*orders)
    assert A==3*2**(60 if q==937 else 122)
    print('2-adic C',A,'gcd with conic C',gcd(C,A))
    # Endpoint of minimum over r in the moment argument.
    assert min(2*r*max(1,q+1-2*r) for r in range(1,q))==q+1

def mul(a,b):
    x,y,z,w=a
    return tuple(sum(u*v for u,v in zip(row,b)) for row in (
        (x,-y,-z,-w),(y,x,-w,z),(z,w,x,-y),(w,-z,y,x)))

def conj(a):
    return (a[0],-a[1],-a[2],-a[3])

def word(S,labels):
    a=(1,0,0,0)
    for d,i in enumerate(labels):
        s=S[int(i)-1]
        a=mul(a,conj(s) if d%2 else s)
    return a

for k,g,E,goal,m,labels in (
    (6,12,20,84,128,('6242361','5353143','14535')),
    (8,6,10,46,32,('8518','4514','15'))):
    S=([(2,*(sign*int(i==j) for j in range(3))) for sign in (1,-1) for i in range(3)]
       if k==6 else [(2,x,y,t*x*y) for t in (1,-1) for x,y in product((-1,1),repeat=2)])
    print('k',k,'colors',S)
    for a,b,c in combinations_with_replacement(range(1,E+1),3):
        if a+b>=g and a%2==b%2==c%2 and a+b+c<=E:
            assert 4*(2*a+b+c)>=goal
            print('shape',(a,b,c),'max bad h',(goal-1-4*(a+b+c)-2)//2)
    voltages=[sum((-1)**d*(int(i)>k//2) for d,i in enumerate(w)) for w in labels]
    assert len(set(voltages))==1
    print('cyclic voltages',voltages)
    ends=[word(S,w) for w in labels]
    for v in ends[1:]:
        x,*y=mul(conj(ends[0]),v)
        assert x%2==1
        residues=[u*pow(x,-1,m)%m for u in y]
        assert all(y%(m//2)==0 for y in residues)
        assert (len(set(residues))==1 if k==6 else sum(residues)%m==0)
    A,B,C=labels
    loop=A+B[::-1]+C+A[::-1]+B+C[::-1]
    assert all(a!=b for a,b in zip(loop,loop[1:]+loop[0]))
    W=2*len(loop)+sum((int(a)>k//2)==(int(b)>k//2) for a,b in zip(loop,loop[1:]+loop[0]))
    assert W==goal
    print('reduced balanced witness',labels,'external steps',len(loop),'decorated length',W)
assert lcm(2*131072,3*1024)==3*2**18
