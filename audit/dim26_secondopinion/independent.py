"""Check the degree-four contour with interval rectangles, a polynomial root
test at the midpoint, spectral variation, and a polygon through box overlaps.
The numerical proposals are untrusted. Only integer tests count as proof.
Run with assertions enabled. Requires walks.py and Python 3.9+.
"""
from math import isqrt
import sys
from walks import compute
if not __debug__: raise RuntimeError('Enable assertions')
P,D,C=compute()
B=10**21
def scale(n): return n*(B//10000)
strict="--strict" in sys.argv
RADIUS=scale(9932 if strict else 9950)
MARGIN=scale(15 if strict else 5)
def up(n,d=B):
    assert d>0
    return -((-n)//d)
class Wide(Exception): pass
def prod(a,b,c,d):
    p=a*c,a*d,b*c,b*d
    return min(p)//B,up(max(p))
def sq(a,b):
    return (0 if a<=0<=b else min(a*a,b*b)),max(a*a,b*b)
def rat(a,b,c,d):
    if c<=0: raise Wide
    return a*B//(c if a<0 else d),up(b*B,c if b>0 else d)
class Box:
    # Scaled real and imaginary closed intervals
    def __init__(self,a,b,c,d): 
        assert a<=b and c<=d
        self.a,self.b,self.c,self.d=a,b,c,d
    def widen(self,r): return Box(self.a-r,self.b+r,self.c-r,self.d+r)
    def __add__(s,t):
        return Box(s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d)
    def __sub__(s,t):
        return Box(s.a-t.b,s.b-t.a,s.c-t.d,s.d-t.c)
    def __rmul__(s,k):
        assert k>=0
        return Box(k*s.a,k*s.b,k*s.c,k*s.d)
    def __mul__(s,t):
        a,b=prod(s.a,s.b,t.a,t.b)
        c,d=prod(s.c,s.d,t.c,t.d)
        e,f=prod(s.a,s.b,t.c,t.d)
        g,h=prod(s.c,s.d,t.a,t.b)
        return Box(a-d,b-c,e+g,f+h)
    def s2(s):
        a,b=sq(s.a,s.b)
        c,d=sq(s.c,s.d)
        return a+c,b+d # B**2 scale
    def upper(s): return isqrt(s.s2()[1])+1
    def lower(s): return isqrt(s.s2()[0])
    def inv(s):
        a,b=s.s2()
        return Box(*rat(s.a,s.b,a//B,up(b)),*rat(-s.d,-s.c,a//B,up(b)))
def pt(x,y=0): return Box(x,x,y,y)
one=pt(B)
alpha,beta=pt(scale(4200),scale(-1000)),pt(scale(1000),scale(-500))
target=pt(scale(3495),scale(9000))
def gp(z,w):
    x,y=z
    a,b=w
    return (x*a-y*b,x*b+y*a)
def ga(z,w): return z[0]+w[0],z[1]+w[1]
def poly(A,H):
    result=[(0,0)]*(len(A)+len(H)-1)
    for i,a in enumerate(A):
        for j,h in enumerate(H): result[i+j]=ga(result[i+j],gp(a,h))
    return result
def sum_poly(*terms):
    result=[(0,0)]*max(len(p) for v,p in terms)
    for v,p in terms:
        for i,(x,y) in enumerate(p): result[i]=ga(result[i],(v*x,v*y))
    return result

def root(x,y):
    # Untrusted heuristic proposal via the isolated K_{3,3} Green function.
    z=complex(x/B,y/B)
    h=1/z
    for i in range(95):
        d=z-h
        a=d*d
        # h_next = 1/(h+M(d)/N(d))
        h=1/(h+(a**3-9*a*a+18*a-6)/(d*(a*a-6*a+6)))
    hx,hy=round(B*h.real),round(B*h.imag)
    H=[(hx,hy),(1,0)]
    db=[(x-hx,y-hy),(-1,0)]
    powers=[[(1,0)]]
    for j in range(6): powers.append(poly(powers[-1],db))
    p=powers
    M=sum_poly((1,p[6]),(-9*B**2,p[4]),(18*B**4,p[2]),(-6*B**6,p[0]))
    N=sum_poly((1,p[5]),(-6*B**2,p[3]),(6*B**4,p[1]))
    F=sum_poly((1,poly(H,M)),(1,poly(poly(H,H),N)),(-B**2,N))
    # Rouché around the proposal. All Gaussian integer coefficients are exact.
    r=B//10**10
    assert hy+r<0
    assert sum((abs(a)+abs(b))*r**i for i,(a,b) in enumerate(F) if i!=1)<max(map(abs,F[1]))*r
    return pt(hx,hy).widen(r)

def weight(opp,same):
    b=max(opp,same)
    if 5*b>=B: raise Wide
    # Lump the coefficients of all 6..16 terms into one rational.
    w=sum(c*opp**i*same**(j-1-i)*B**(16-j) for j,row in P.items() for i,c in enumerate(row))
    return up(w,B**14)+up(C*5*b**17,(B**2-25*b*b)*B**14)

def check(box):
    x,y=(box.a+box.b)//2,(box.c+box.d)//2
    delta=max(x-box.a,box.b-x,y-box.c,box.d-y)
    assert (box.a==box.b or box.c==box.d) and delta<y
    m=pt(x,y)
    h0=root(x,y)
    d=m-h0
    hlist=[]
    v=pt(0)
    for k in [0,1,1,2,2]:
        v=(d-k*v).inv()
        hlist.append(v)
    G0=(d-3*v).inv()
    def extend(t): # scalar diagonal resolvent variation via spectral measure
        assert t.d<0
        return t.widen(up(-t.c*delta,y-delta))
    h=extend(h0)
    G=extend(G0)
    g=one-box*G
    paths=[]
    z=one
    for v in reversed(hlist):
        z=z*extend(v)
        paths.append(z)
    w_abs,w_phase=[],[]
    for entries in [[(0,1),(2,4),(4,4)],[(1,3),(3,6)]]:
        abs2=0
        pair=pt(0)
        for j,k in entries:
            abs2+=k*paths[j].s2()[1]
            pair=pair+k*(paths[j]*paths[j])
        w_abs.append(abs2)
        w_phase.append(((h*h)*pair).upper())
    Z=3*w_abs[0]+2*w_abs[1] # B^2
    H=h.s2()[1] # B^2
    A=Z*H # B^4
    if A>=B**4: raise Wide
    Pf=up((B**2+Z)*B**3,B**4-A)
    Wa=weight(*[up(H*w,B**3) for w in w_abs])
    Wp=weight(*w_phase)
    shift=Box(0,0,B**2//(2*box.d),up(B**2,2*box.c))
    # Construct residuals explicitly, accumulating both absolute and bilinear costs.
    cost=[]
    phase=[]
    for k,t in [(-1,0),(0,0),(1,2),(2,4),(2,6),(3,6)]:
        if k<0: pieces=[(one,h)]
        else:
            pieces=[(one,h-alpha),(alpha,box*alpha-one-k*beta)]
            pieces += [(beta,box*beta-alpha)]*k+[(pt(0),pt(0)-beta)]*t
        cost.append(up(sum(r.s2()[1] for f,r in pieces),2*box.c))
        c=pt(0)
        for f,r in pieces: c=c+(f+shift*r)*r
        phase.append(c.upper())
    absolute=(max(cost)*B+(Pf-B)*max(cost[:4]))*Wa
    paired=Pf*max(phase)*Wp
    err=up((absolute+paired)*G.s2()[1]*box.upper(),B**5)
    return g-target,g.upper()+err,(g-target).lower()-err
def subdiv(start,end,contour):
    (a,c),(b,d)=start,end
    box=Box(min(a,b),max(a,b),min(c,d),max(c,d))
    try:
        z,top,margin=check(box)
        if top<RADIUS and (not contour or margin>MARGIN):
            return [(z,top,margin)]
    except Wide: pass
    mid=((a+b)//2,(c+d)//2)
    assert mid!=start and mid!=end
    return subdiv(start,mid,contour)+subdiv(mid,end,contour)
def overlap(p,q):
    x,y=max(p.a,q.a),max(p.c,q.c)
    assert x<=min(p.b,q.b) and y<=min(p.d,q.d)
    return x,y
def winding(row):
    # Every edge is in a single convex interval box. Use the positive imaginary ray.
    vertices=[overlap(a[0],b[0]) for a,b in zip(row,row[1:]+row[:1])]
    w=0
    for (x,y),(u,v) in zip(vertices,vertices[1:]+vertices[:1]):
        if x>0>=u and x*v-u*y>0: w+=1
        if x<=0<u and x*v-u*y<0: w-=1
    return w
def point(x,y): return scale(x*10),scale(y*10)
def main():
    print('required radius <',RADIUS,'and margin >',MARGIN,'with denominator',B)
    vertices=[point(2218,116),point(2392,116),point(2392,210),point(2218,210)]
    perimeter=[]
    for a,b in zip(vertices,vertices[1:]+vertices[:1]):
        row=subdiv(a,b,True)
        print('edge',len(row),'boxes.  Upper density numerator',max(r[1] for r in row),'lower margin numerator',min(r[2] for r in row),flush=True)
        perimeter.extend(row)
    w=winding(perimeter)
    print('winding',w,'boxes',len(perimeter))
    assert w==2
    acc=subdiv(point(2305,210),point(2305,2400),False)
    print('access boxes',len(acc),'upper density numerator',max(r[1] for r in acc))
    print('All upper and lower bounds above have denominator',B)
if __name__=='__main__': main()
