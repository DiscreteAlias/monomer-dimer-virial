"""Python 3.9+, standard library only. Weighted theta and order certificates."""
from itertools import product,combinations
from collections import defaultdict

def mul(a,b):
    r,i,j,k=a
    s,x,y,z=b
    return (r*s-i*x-j*y-k*z,r*x+i*s+j*z-k*y,r*y+j*s+k*x-i*z,r*z+k*s+i*y-j*x)

def conj(a):
    r,i,j,k=a
    return r,-i,-j,-k

def check(p):
    if p==5:
        S=[(2,*(s*(i==j) for j in range(3))) for s in (1,-1) for i in range(3)]
        q,g,target=128,12,84
        limit={4:0,5:2,6:4,7:2,8:0}
    else:
        S=sorted([(2,*v) for v in product((1,-1),repeat=3)],key=lambda a:sum(x<0 for x in a)%2)
        q,g,target=32,6,46
        limit={2:1,3:3,4:1}
    n=len(S)//2
    def norm(a):
        i=next(j for j in range(4) if a[j]%2)
        u=pow(a[i],-1,q)
        b=[x*u%q for x in a]
        assert sum(x%2 for x in b)==1
        t=q//2
        j,k,l=[j for j in range(4) if j!=i]
        if p==5:
            if b[j]>=t:
                b[j]^=t
                b[k]^=t
                b[l]^=t
        else:
            b[l]=b[l]%t+((b[j]^b[k]^b[l])&t)
            b[j]%=t
            b[k]%=t
        return tuple(b)
    start=(1,0,0,0)
    gens=[mul(s,conj(S[0])) for s in S[1:]]
    side={start}
    pending=[start]
    while pending:
        a=pending.pop()
        for s in gens:
            b=norm(mul(a,s))
            if b not in side:
                side.add(b)
                pending.append(b)
    print('p',p,'vertices',2*len(side),flush=True)
    slots=defaultdict(list)
    seen=set()
    def walk(a,path,h):
        d=len(path)
        use=d in limit and h<=limit[d]
        if d<g//2 or use:
            # Postmultiply odd endpoints by the same unit to put them on side zero.
            e=(d%2,norm(mul(a,conj(S[0])) if d%2 else a))
            if d<g//2:
                assert e not in seen
                seen.add(e)
            if use: slots[e].append((path,h))
        if d==max(limit):return
        for i,s in enumerate(S):
            if d and path[-1]==i:continue
            new=h+(d>0 and i//n==path[-1]//n)
            if d+1>=g//2 and new>limit[d+1]:continue
            walk(mul(a,conj(s) if d%2 else s),path+(i,),new)
    walk(start,(),0)
    count=0
    for choices in slots.values():
        for triple in combinations(choices,3):
            paths=[x[0] for x in triple]
            if any(len({a[i] for a in paths})<3 for i in (0,-1)):continue
            count+=1
            cost=4*sum(map(len,paths))+2*sum(x[1] for x in triple)
            cost+=sum(3 if len({a[i]//n for a in paths})==1 else 1 for i in (0,-1))
            assert cost>=target,(paths,cost)
    print('girth ball',len(seen),'candidate paths',sum(map(len,slots.values())),'triples checked',count,flush=True)
if __name__=='__main__':
    for p in (5,7):check(p)
