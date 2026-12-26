"""Check all internal paths, turn multiplicities, and revisited block cost cases."""
from collections import Counter
def internal(path):
    yield path
    for x in range(6):
        if x//3 != path[-1]//3 and x not in path:
            yield from internal(path+(x,))
seen=Counter()
for label in range(6):
    paths=list(internal((label,)))
    assert Counter(len(p)-1 for p in paths)==dict(enumerate([1,3,6,12,12,12]))
    for dest in range(6):
        if label==dest: continue
        fixed=Counter(len(p)-1 for p in paths if p[-1]==dest)
        assert fixed==({1:1,3:4,5:4} if label//3!=dest//3 else {2:3,4:6})
    for p in paths:
        for x in range(6):
            if x==p[-1]: continue # closing label differs from first departure
            kind='exceptional' if len(p)==1 else 'ordinary'
            if x in p:
                seen[kind,'missing']+=1
                continue
            # At every allowed internal continuation allow its own external edge too.
            children=[y for y in range(6) if y//3!=x//3 and y not in p]
            t=0
            for y in children:
                t+=1+sum(z//3!=y//3 and z not in p and z!=x for z in range(6))
            k=len(children)
            if kind=='ordinary':
                assert k in (0,1,2) and t<=2*k
            else:
                assert k in (2,3) and t<=6
            seen[kind,k,t]+=1
print('All internal paths and reentry cases checked.')
for item,count in seen.items(): print(item,count)
