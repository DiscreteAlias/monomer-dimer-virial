"""Exact nonbacktracking return counts. Positions are compressed as integers.
A state stores the global signed color totals w. In cases 'hex' and 'min'
we remove multiples of the half-difference vector by imposing w[0]=0.
The two extra coordinates in 'hex' are the coefficients of 1 and omega.
The 'multi' cases use all oriented edge counts over the finite base.
"""
from collections import defaultdict

def returns(n,kind,s,verbose=False):
    k=2*n
    m=3 if kind=='multi3' else 2
    layer=kind.startswith('multi')
    assert s<15
    unit=[1<<(6*j) for j in range(k*(m if layer else 1)+2)]
    # Each raw coordinate has absolute value <= s, after normalization <= 2s.
    # Distinct such tuples cannot collide by reduction modulo 64 and induction.
    shift=sum(unit[:n])-sum(unit[n:k])
    def moves(t,i):
        sign=1-2*(i%2)
        for j in range(k):
            if layer:
                u=t if sign==1 else (t-j)%m
                yield (t+sign*j)%m, sign*unit[u*k+j]
                continue
            w=sign*unit[j]
            if kind in ('min','hex') and j==0: w-=sign*shift
            if kind=='hex':
                x=(t-(sign==-1 and j<n))%3
                delta=(unit[k],unit[k+1],-unit[k]-unit[k+1])[(x+j)%3]
                w+=sign*(1 if j<n else -1)*delta
                yield (t+sign*(j<n))%3,w
            else: yield 0,w
    T={(0,0):1}
    old={}
    nb=[0]
    for j in range(1,s+1):
        M=[tuple(moves(t,j-1)) for t in range(m if layer else 3)]
        cur=defaultdict(int)
        for (u,x),v in T.items():
            for y,r in M[u]:cur[y,x+r]+=v
        for x,v in old.items():cur[x]-=v*(k if j==2 else k-1)
        old,T=T,{p:v for p,v in cur.items() if v}
        assert all(v>0 for v in T.values()) and sum(T.values())==k*(k-1)**(j-1)
        C=sum(v*v for v in T.values())
        assert C%k==0
        B=C//k-(k-1)**(j-1)-sum(nb[j-i]*(k-2)*(k-1)**(i-1) for i in range(1,j))
        assert B>=0
        nb.append(B)
        if verbose:print(n,kind,j,'closed per first edge',B,'squared count per first edge',C//k)
    return nb[1:],C//k

if __name__=='__main__':
    for n,kind,s in [(3,'hex',8),(4,'min',7),(3,'multi2',8),(4,'dip',7),(3,'multi3',8),(4,'multi2',7),(3,'min',8),(3,'dip',8)]:
        returns(n,kind,s,True)

