"""Exact short-chain and circulation checks for independent.md (Python 3)."""
from fractions import Fraction as Q
from itertools import product
from collections import deque


def color_numerator(a, n):
    return n * sum(x*x for x in a) - sum(a[:n])**2 - sum(a[n:])**2


def site_minimum(a, n, matched=None):
    """Minimize 2(n-1) times the color squared distance, omitting the actual bond."""
    halves = sum(a[:n]), sum(a[n:])
    s = -1 if sum(a) else 1
    cross = [n*x - halves[i//n] for i, x in enumerate(a)]
    center = 9*color_numerator(a, n) + 2*(n-1)
    return min(center - 2*s*(n*(i == j) - (i//n == j//n))
               + 6*(-cross[i] + s*cross[j])
               for i in range(2*n) for j in range(2*n)
               if not i == j == matched)


def allowed_counts(n, k):
    """Reduced words at lengths 1-4. All signed counts at lengths 5-6."""
    d = 2*n
    values = {(0,)*d}
    for j in range(k):
        step = 1 if j%2 == 0 else -1
        if k <= 4:
            if j == 0:
                states = {((0,)*d, -1)}
            states = {(a[:i] + (a[i]+step,) + a[i+1:], i)
                      for a, last in states for i in range(d) if i != last}
            values = {a for a, _ in states}
        else:
            values = {a[:i] + (a[i]+step,) + a[i+1:] for a in values
                      for i in range(d)}
    # Sort within halves and exchange halves for symmetry.
    return {min(tuple(sorted(a[:n]))+tuple(sorted(a[n:])),
                tuple(sorted(a[n:]))+tuple(sorted(a[:n]))) for a in values}


def uniform_residual(n, N, k, R, a):
    q = Q(color_numerator(a,n), 2*(n-1))
    b = sum(a[:n])-sum(a[n:])
    A = Q(2*n-1, 4*(n-1))
    return Q(b*b,4*n) + A*Q(N,N-2)*(k-R-(4*(n-1)*q+b*b)/(n*N))


def simple_residual(n, N, k, R, a):
    q = Q(color_numerator(a,n), 2*(n-1))
    return (n*N*(k-R)-4*(n-1)*q)/(2*((n-1)*(N-2)+1))


def short_checks():
    for n in (2,3,4,5,8):
        D, s = 2*n, 2*n-1
        r2, r3 = (3-Q(1,n))/s, Q(3,s)
        for l, limit in ((2,r2), (3,r3)):
            exact = Q(2*s,s*s-1)*(1-Q(1,s**l)) + Q(2*l*l,D*(D*D+1))
            assert exact <= limit
        # For k=5,6 we include all chains, ignoring adjacency constraints.
        for k in range(1,7):
            vectors = allowed_counts(n,k)
            minima = {}
            for a in vectors:
                assert sum(a) == k%2
                q = Q(color_numerator(a,n), 2*(n-1))
                assert q >= 1 or q == Q(k%2,2)
                if 2 <= k <= 4 and q<1:
                    assert n==2 and k in (3,4) and abs(sum(a[:n])-sum(a[n:])) == k
                color = Q(site_minimum(a,n,a.index(1) if k == 1 else None),2*(n-1))
                for N in (D*D+2, 10000):
                    R = Q(k*(N-1),n*N)
                    Ru = min(R, {3:r3,5:r2+r3,6:2*r3}.get(k,R))
                    gaps = {'uniform':color+uniform_residual(n,N,k,Ru,a)}
                    if n>=3:
                        gaps['simple'] = color+simple_residual(n,N,k,R,a)
                    for label, gap in gaps.items():
                        assert gap>=3, (n,N,k,a,label,gap)
                        assert k!=1 or gap==3
                        minima[label] = min(minima.get(label, gap), gap)
            print(f'n={n} k={k} orbits={len(vectors)}',
                  ' '.join(f'{label}>={gap}' for label,gap in minima.items()))


def invert(M):
    """Small rational Gauss--Jordan inversion."""
    n = len(M)
    H = [[Q(x) for x in row]+[Q(i==j) for j in range(n)]
         for i,row in enumerate(M)]
    for i in range(n):
        j = next(j for j in range(i,n) if H[j][i])
        H[i], H[j] = H[j], H[i]
        pivot = H[i][i]
        H[i] = [x/pivot for x in H[i]]
        for j in range(n):
            scale = H[j][i]
            if i!=j and scale:
                H[j] = [a-scale*b for a,b in zip(H[j],H[i])]
    return [row[n:] for row in H]


def explicit_base():
    """The (13,4,1) difference set gives a 4-regular bipartite graph of girth 6."""
    N, n, shifts = 26, 2, (0,1,3,9)
    assert sorted((i-j)%13 for i in shifts for j in shifts if i!=j)==list(range(1,13))
    edges = [(v,13+(v+d)%13,i) for v in range(13) for i,d in enumerate(shifts)]
    adj, L, steps = [[] for _ in range(N)], [[0]*N for _ in range(N)], {}
    for r,(x,y,i) in enumerate(edges):
        L[x][x] += 1
        L[y][y] += 1
        L[x][y] -= 1
        L[y][x] -= 1
        steps[x,y] = r,1
        steps[y,x] = r,-1
        adj[x].append(y)
        adj[y].append(x)
    H = [row + [Q(0)] for row in invert([row[:-1] for row in L[:-1]])]+[[Q(0)]*N]
    resistance = {}
    for v in range(N):
        dist, que = {v:0}, deque([v])
        while que:
            x = que.popleft()
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x]+1
                    que.append(y)
        for w in range(N):
            R = H[v][v]+H[w][w]-2*H[v][w]
            resistance.setdefault(dist[w],set()).add(R)
            assert R <= dist[w]*Q(N-1, n*N)
    assert resistance[1] == {Q(N-1, n*N)}
    assert max(resistance[2]) <= Q(5,6) and max(resistance[3]) <= 1
    print('Explicit girth-six graph effective resistances',
          {d:sorted(map(str,values)) for d,values in sorted(resistance.items())})
    # Find simple cycles, including disjoint pairs, avoiding a designated path.
    def walks(path, length):
        if len(path)==length+1:
            yield path
            return
        for v in adj[path[-1]]:
            if v not in path:
                yield from walks(path+(v,),length)
    cycles = [w+(v,) for v in range(N) for w in walks((v,),5) if v in adj[w[-1]]]
    P = next(walks((0,),3))
    C1,C2 = next((a,b) for a in cycles if set(P).isdisjoint(a)
                 for b in cycles if set(P+a).isdisjoint(b))
    count = 0
    for path in ((0,), P[:2], P, P[:3]):
        for x,y in product(range(-2,3),repeat=2):
            c = [0]*len(edges)
            for w,mult in ((path,1),(C1,x),(C2,y)):
                for v,z in zip(w,w[1:]):
                    r,sgn = steps[v,z]
                    c[r] += mult*sgn
            k = sum(t*t for t in c)
            if k == 0:
                continue
            a = tuple(sum(c[r] for r,e in enumerate(edges) if e[2]==i) for i in range(4))
            v,w = path[0],path[-1]
            R = H[v][v]+H[w][w]-2*H[v][w]
            pot = [H[i][w]-H[i][v] for i in range(N)]
            # Compute cycle projection, then remove all mean-zero global colors.
            z = [c[r]-(pot[j]-pot[i]) for r,(i,j,h) in enumerate(edges)]
            assert sum(t*t for t in z)==k-R
            f = [z[r]-Q(2,N)*(a[h]-Q(sum(a),4)) for r,(_,_,h) in enumerate(edges)]
            b = sum(a[:2])-sum(a[2:])
            exact = Q(b*b,8)+Q(3*N,4*(N-2))*sum(t*t for t in f)
            assert exact==uniform_residual(n,N,k,R,a)
            color = Q(site_minimum(a,n,a.index(1) if k == 1 else None),2*(n-1))
            assert exact+color >= 3
            count += 1
    print('Exact explicit chain tests',count,'including disconnected signed circulations')


if __name__ == '__main__':
    short_checks()
    explicit_base()
