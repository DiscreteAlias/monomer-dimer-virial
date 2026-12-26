"""Enumerate all integral differences of squared norm <=4 for the five target bases."""
from fractions import Fraction as Q
from itertools import combinations, product
from verify import color_numerator, simple_residual, site_minimum


def check(n, m):
    N, r = 2*m, 2*n//m
    assert m*r==2*n
    edges=[]
    for u,d,j in product(range(m),range(m),range(r)):
        color = (j*m+d) if m==3 else d*r+j
        edges.append((u, m+(u+d)%m, color))
    for v in range(N):
        assert sorted(h for u,w,h in edges if v in (u,w))==list(range(2*n))
    # Each difference orientable so that the total color sum is 0 or +1.
    # Every other sign is also visited before deduplication.
    print('n=%d m=%d N=%d d=%d'%(n,m,N,1+(n-1)*N))
    for k in range(1,5):
        low=None
        count=0
        cases=set()
        # The only other possibility is +/-2 on one edge at norm 4.
        # This has boundary of magnitude 2 at both endpoints, hence is impossible.
        for support in combinations(edges,k):
            for signs in product((-1,1),repeat=k):
                deg=[0]*N
                a=[0]*(2*n)
                for (u,v,h),s in zip(support,signs):
                    deg[u]-=s
                    deg[v]+=s
                    a[h]+=s
                if sum(abs(x) for x in deg)>2:
                    continue
                count+=1
                if sum(a)<0: a=[-x for x in a]
                assert sum(a)==k%2
                # In a complete balanced bipartite graph with multiplicity r,
                # R=2/(mr) for same-side distinct vertices (twin neighborhoods).
                # Opposite-side pairs are adjacent and have the Foster value.
                R = Q(0) if not any(deg) else Q(N-1,n*N) if k%2 else Q(1,n)
                cases.add((tuple(a),R))
        for a,R in cases:
            q=Q(color_numerator(a,n),2*(n-1))
            if k==2: assert q>=1
            color=Q(site_minimum(a,n,a.index(1) if k==1 else None),2*(n-1))
            gap=color+simple_residual(n,N,k,R,a)
            assert gap>=3,(n,m,k,R,a,gap)
            if low is None or gap<low: low=gap
        if k==1: assert low==3
        print(f'  k={k}: admissible={count} distinct (a,R)={len(cases)} min D^2={low}')


for pair in ((3,3),(3,2),(4,2),(3,1),(4,1)):
    check(*pair)
n,N=3,8
a=(1,0,0,0,0,0)
gap=Q(site_minimum(a,n),2*(n-1))+simple_residual(n,N,3,Q(N-1,n*N),a)
assert gap==Q(37,13)<3
print('Control, C8 with triple interfaces: k=3 gives D^2=',gap)
