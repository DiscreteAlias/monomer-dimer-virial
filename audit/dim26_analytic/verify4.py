"""An integer disk certificate for degree 4 in dimensions 4 and 5.
Python 3.9+, no libraries required.  Run with assertions enabled.
"""
from collections import defaultdict
from math import isqrt

if not __debug__:raise SystemExit('Enable assertions.')
B = 10**15                          # scale of all disks and real bounds
I = B // 1000
def ceildiv(x, y):
    assert y > 0
    return -(-x // y)

def mul(x, y):
    assert min(x, y) >= 0
    return ceildiv(x*y, B)

def div(x, y):
    assert x >= 0
    return ceildiv(x*B, y)

def norm(x, y):
    return isqrt(x*x+y*y)+1

class Disk:
    """Disk with center (x+iy)/B and radius r/B."""
    __slots__ = ('x', 'y', 'r')
    def __init__(self, x, y=0, r=0):
        self.x, self.y, self.r = x, y, r
    def __abs__(self):
        return norm(self.x, self.y)+self.r
    def __neg__(self):
        return Disk(-self.x, -self.y, self.r)
    def __add__(self, z):
        return Disk(self.x+z.x, self.y+z.y, self.r+z.r)
    def __sub__(self, z):
        return self + (-z)
    def __rmul__(self, k):
        return Disk(k*self.x, k*self.y, abs(k)*self.r)
    def __mul__(self, z):
        radius = mul(abs(self), z.r)+mul(norm(z.x,z.y), self.r)+2
        return Disk((self.x*z.x-self.y*z.y)//B,
                    (self.x*z.y+self.y*z.x)//B, radius)
    def inv(self):
        x, y, r = self.x, self.y, self.r
        den = x*x+y*y
        d = isqrt(den)
        if d <= r:
            raise Wide
        return Disk(x*B*B//den, -y*B*B//den, 2+ceildiv(r*B*B,d*(d-r)))

class Wide(Exception):
    pass

ZERO, ONE, IM = Disk(0), Disk(B), Disk(0,B)
ALPHA, BETA = Disk(420*I,-100*I), Disk(100*I,-50*I)
TARGET = Disk(3495*I//10,900*I)
STRICT = globals().get('STRICT',False)
RHO = 9932*I//10 if STRICT else 995*I
MARGIN = (3 if STRICT else 1)*I//2

def returns():
    """Half-walk tables for the four-dimensional centers."""
    def step(x, label, j):
        z = list(x)
        z[label] += 1 if j%2 else -1
        return tuple(v-z[0] if i<3 else v+z[0] for i,v in enumerate(z))
    def extend(table, j):
        out = defaultdict(int)
        for (x, h, t), v in table.items():
            for i in range(6):
                if i!=h:
                    out[step(x,i,j),i,t+((i<3)!=(h<3))] += v
        return out
    origin = (0,)*6
    F = {(step(origin,0,1),0,0):1}
    L = {(step(origin,i,1),i,0):1 for i in range(1,6)}
    polynomials = []
    for j in range(1,9):
        if j>1:
            F, L = extend(F,j), extend(L,j)
        ends = defaultdict(list)
        sums = defaultdict(int)
        for (x,i,t),v in L.items():
            ends[x].append((i,t,v))
            sums[x] += v
        Q = [0]*(2*j)
        for (x,i,t),v in F.items():
            sums[x] += v
            for k,u,w in ends[x]:
                if i!=k:
                    Q[t+u+((i<3)!=(k<3))] += v*w
        if j>2:
            polynomials.append(Q)
        else:
            assert not any(Q)
    C = sum(v*v for v in sums.values())
    assert C == 6*53209397
    print("Cyclically nonbacktracking return counts", [sum(q) for q in polynomials])
    print("Sum of squares at length 8", C)
    return polynomials, C

def weighted(o,s):
    """Upper bound for the fixed-first-edge sum using the two turn weights."""
    b = max(o,s)
    if 5*b>=B:
        raise Wide
    total = 0
    for Q in POLYS:
        d = len(Q)-1
        total += ceildiv(sum(w*o**i*s**(d-i) for i,w in enumerate(Q) if w), B**(d-1))
    # C/5 * b^15 * (5b)^2/(1-(5b)^2), all scaled by B.
    return total + ceildiv(5*C*b**17, B**14*(B*B-25*b*b))

def cavity(l):
    # Floating point only proposes the disk center. Containment proves it.
    lam = complex(l.x/B,l.y/B)
    q = 1/lam
    for _ in range(48):
        a = 0j
        for k in (0,1,1,2,2):
            a = 1/(lam-q-k*a)
        q = 1/(lam-3*a)
    center = Disk(round(q.real*B),round(q.imag*B))
    radius = l.r + 1000
    for _ in range(12):
        h = Disk(center.x,center.y,radius)
        if h.y+h.r>=0:
            raise Wide
        a = [ZERO]*6
        for j in range(5,0,-1):
            a[j]=(l-h-(3-(j+1)//2)*a[(j+1)%6]).inv()
        image=(l-3*a[1]).inv()
        reach = abs(image-center)
        if reach < radius:
            return h,a
        radius = 5*reach//4+1
    raise Wide

def estimate(l):
    h,a = cavity(l)
    G = h * (ONE-h*h).inv()
    g = ONE-l*G
    # Internal products for absolute squares and complex squares.
    z = [B]
    u = h*h
    U, V = ZERO, ZERO
    for j, mult in enumerate((1,3,4,6,4),start=1):
        z.append(mul(z[-1],mul(abs(a[j]),abs(a[j]))))
        u = u*(a[j]*a[j])
        if j%2: U = U+mult*u
        else: V = V+mult*u
    so = z[1]+4*z[3]+4*z[5]
    ss = 3*z[2]+6*z[4]
    H = mul(abs(h),abs(h))
    o,s = mul(H,so), mul(H,ss)
    A = 3*o+2*s
    if A>=B:
        raise Wide
    P = div(B+3*so+2*ss, B-A)
    # Error per boundary parent. t is the upper bound on grandchildren.
    twoeta = 2*(l.y-l.r)
    if twoeta<=0:
        raise Wide
    shift = IM * Disk(2*l.y,0,2*l.r).inv()
    costs = [div(H,twoeta)]
    phases = [abs(h+shift*(h*h))]
    r = h-ALPHA
    w = l*BETA-ALPHA
    for k,t in ((0,0),(1,2),(2,4),(2,6),(3,6)):
        v = l*ALPHA-ONE-k*BETA
        D = r+ALPHA*v+k*(BETA*w)
        J = r*r+v*v+k*(w*w)+t*(BETA*BETA)
        phases.append(abs(D+shift*J))
        costs.append(ceildiv(abs(r)**2+abs(v)**2+k*abs(w)**2+t*abs(BETA)**2, twoeta))
    absolute = max(costs)+mul(P-B,max(costs[:-2]))
    complex_part = mul(P,max(phases))
    err = mul(absolute,weighted(o,s))+mul(complex_part,weighted(abs(U),abs(V)))
    err = mul(mul(abs(l),mul(abs(G),abs(G))),err)
    return g,err

def points(x,y):
    return (x*I,y*I)

def line(start,end,contour,depth=0):
    x,y=start
    u,v=end
    assert x==u or y==v
    xm,ym=(x+u)//2,(y+v)//2
    l = Disk(xm,ym,(abs(u-x)+abs(v-y)+1)//2)
    try:
        g,err = estimate(l)
        d = g-TARGET
        margin = isqrt(d.x*d.x+d.y*d.y)-d.r-err
        if abs(g)+err<RHO and (not contour or margin>MARGIN):
            return [(d.x,d.y,abs(g)+err,margin,depth)]
    except Wide:
        pass
    assert depth<25
    mid=(xm,ym)
    return line(start,mid,contour,depth+1)+line(mid,end,contour,depth+1)

def winding(row):
    total = 0
    for (x,y,*_), (u,v,*_) in zip(row,row[1:]+row[:1]):
        assert (x-u)**2+(y-v)**2 < x*x+y*y
        det = x*v-y*u
        total += int(y<=0<v and det>0)-int(v<=0<y and det<0)
    return total

def summary(label,row):
    print(label,"segments",len(row),"max depth",max(k[-1] for k in row))
    print("  max density <= 0.%015d" % max(k[2] for k in row))
    if label=="Contour":
        print("  min margin >= 0.%015d" % min(k[3] for k in row))

if __name__=="__main__":
    POLYS,C = returns()
    vertices=[points(2218,116),points(2392,116),points(2392,210),points(2218,210)]
    perimeter = []
    for v,w in zip(vertices,vertices[1:]+vertices[:1]):
        perimeter.extend(line(v,w,True))
    summary('Contour',perimeter)
    index = winding(perimeter)
    assert index==2
    print("  winding",index)
    access = line(points(2305,210),points(2305,2400),False)
    summary("Access",access)
    assert 3*2218**2-210**2>12*1000**2
    print("Verified.")
