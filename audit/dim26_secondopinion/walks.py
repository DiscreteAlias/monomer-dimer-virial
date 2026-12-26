"""Independent forward dynamic program on a pair of triangular lattices.
Python 3.9+ standard library only.  Weighted polynomials are packed in base 2**40.
"""
from collections import defaultdict

L = [(1,0,0,0),(0,1,0,0),(-1,-1,0,0),(0,0,1,0),(0,0,0,1),(0,0,-1,-1)]
O = (0,0,0,0)
def step(p,i,sign):
    a,b,c,d=p
    e,f,g,h=L[i]
    return (a+sign*e,b+sign*f,c+sign*g,d+sign*h)
def compute():
    # Feasibility filter for the last eight steps, allowing extra reversals.
    valid=[{O}]
    for j in range(1,9):
        valid.append({step(p,i,(-1)**(j+1)) for p in valid[-1] for i in range(6)})
    # Keep the first label fixed.  States are (triangular-coordinate endpoint, last label).
    # Extract all cyclic and noncyclic returns during one forward pass to length 16.
    tbl={L[0]:[1,0,0,0,0,0]}
    digits=40
    assert 5**15 < (1<<digits)
    P,D={},{}
    for j in range(2,17):
        sign=(-1)**(j+1)
        new=defaultdict(lambda:[0]*6)
        for p,w in tbl.items():
            a,b=sum(w[:3]),sum(w[3:])
            for i in range(6):
                z=step(p,i,sign)
                if j>8 and z not in valid[16-j]: continue
                u=(a+(b<<digits) if i<3 else b+(a<<digits))-w[i]
                if u: new[z][i]+=u
        tbl=new
        if j%2==0:
            w=tbl.get(O,[0]*6)
            def unpack(n):
                assert 0<=n<1<<(digits*j)
                return tuple((n>>(digits*t))%2**digits for t in range(j))
            P[j]=unpack(sum(w[1:]))
            D[j]=6*sum(unpack(sum(w)))
    # Cancel the maximum inverse run across the junction of two length-eight
    # nonbacktracking paths.  For r in 1..7, insert one of 4*5**(r-1) excursions.
    C=D[16]+sum(4*5**(r-1)*D[16-2*r] for r in range(1,8))+6*5**7
    return P,D,C
if __name__=='__main__':
    P,D,C=compute()
    for j,q in P.items(): print(j, 'cyclic',sum(q),'all NB',D[j], 'polynomial',q)
    print('C',C)
    assert C==319256382
