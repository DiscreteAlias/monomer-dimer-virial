"""Exact spectral winding certificate. Only guesses use floating point.
All inequalities use integers, with parameter units of 1/Q.
"""
from math import isqrt
from returns import returns
Q=10**12
EPS=1000 # prescribed diagonal residual 10^-9
def up(x,y):
    assert y>0
    return -(-x//y)
def mul(x,y):
    assert x>=0 and y>=0
    return up(x*y,Q)
def ratio(x,y):
    assert x>=0
    return up(x*Q,y)
def sq(x):return mul(x,x)
def length(x,y):return isqrt(x*x+y*y)+1

class D:
    """Closed disk centered at (x + iy)/Q with radius r/Q."""
    __slots__=('x','y','r')
    def __init__(self,x,y=0,r=0):
        self.x,self.y,self.r=x,y,r
    def __add__(self,b):return D(self.x+b.x,self.y+b.y,self.r+b.r)
    def __sub__(self,b):return D(self.x-b.x,self.y-b.y,self.r+b.r)
    def __mul__(self,b):
        if isinstance(b,int):return D(self.x*b,self.y*b,self.r*abs(b))
        r=mul(length(self.x,self.y),b.r)+mul(length(b.x,b.y)+b.r,self.r)+2
        return D((self.x*b.x-self.y*b.y)//Q,(self.x*b.y+self.y*b.x)//Q,r)
    def __abs__(self):return length(self.x,self.y)+self.r
    def conj(self):return D(self.x,-self.y,self.r)

one=D(Q)

def guess(z):return D(round(Q*z.real),round(Q*z.imag))
def ratios(n,L):
    l=complex(L.x/Q,L.y/Q)
    h=1/l
    a=[0j]*(2*n+1)
    for _ in range(74):
        for j in range(2*n-1,0,-1):
            a[j]=1/(l-h-(n-(j+1)//2)*a[j+1])
        h=1/(l-n*a[1])
    root=guess(1/(l-h-n*a[1]))
    H=guess(h)
    T=[guess(z) for z in a]
    def diag(v,childsum):
        x,y=v.x,v.y
        d=x*x+y*y
        dx=x*Q*Q+(childsum.x-L.x)*d
        dy=-y*Q*Q+(childsum.y-L.y)*d
        assert v.y<0 and childsum.r==0
        assert dx*dx+dy*dy < (EPS*d)**2
    diag(root,H+T[1]*n)
    diag(H,T[1]*n)
    for j in range(1,2*n):diag(T[j],H+T[j+1]*(n-(j+1)//2))
    def verify(v):
        return D(v.x,v.y,up((EPS+L.r)*(-v.y),L.y-L.r-2*EPS))
    return verify(root),verify(H),[verify(v) for v in T[1:2*n]]

def bound_factor(n,L,H):
    # R is within 1/(2 eta) of -i/(2 eta).
    upper=up(Q*Q,2*(L.y-L.r))
    lower=Q*Q//(2*(L.y+L.r))
    center=(upper+lower)//2
    mult=D(0,center,upper-center)
    worst=abs(H+mult*(H*H))+mul(upper,sq(abs(H)))
    if n==3:
        a,b=D(380,-110)*(Q//1000),D(74,-107)*(Q//1000)
    else:
        a,b=D(350,-140)*(Q//1000),D(64,-58)*(Q//1000)
    p=H-a
    t=L*b-a
    v=L*a-one
    # Increasing the grandchild count to n*k cannot decrease this sum.
    for k in range(n+1):
        r=v-b*k
        centerterm=p+a*r+b*t*k
        squares=p*p+r*r+t*t*k+b*b*(n*k)
        penalty=sq(abs(p))+sq(abs(r))+k*sq(abs(t))+k*n*sq(abs(b))
        worst=max(worst,abs(centerterm+mult*squares)+mul(upper,penalty))
    return worst

def cover_tail(n,b,counts):
    k=2*n
    seq,C=counts
    # Horner in b^2. Round upwards after multiplication by large counts.
    x=sq(b)
    a=(k-1)**2*x
    y=up(C*k*a*Q,(k-1)*(Q-a))+seq[-1]*Q
    for v in reversed(seq[2:-1]):y=mul(y,x)+v*Q
    assert seq[0]==seq[1]==0
    for _ in range(5):y=mul(y,b)
    return y

def inspect(n,L,counts,access=False):
    G,H,T=ratios(n,L)
    z=Q
    odd=even=0
    for j,v in enumerate(T,1):
        z=mul(z,(n-j//2)*sq(abs(v)))
        if j%2:odd+=z
        else:even+=z
    A=mul(odd+even,sq(abs(H)))
    b=mul(max(up(odd,n),up(even,n-1)),sq(abs(H)))
    assert A<Q and (2*n-1)*b<Q
    if access:
        F=abs(H)+ratio(Q+sq(abs(H)),L.y-L.r)
    else:F=bound_factor(n,L,H)
    M=mul(mul(abs(L),F),mul(sq(abs(G)),ratio(Q+odd+even,Q-A)))
    E=mul(M,cover_tail(n,b,counts))
    return one-L*G,E

def circle(n,counts,s=2048):
    if n==3:
        c=D(2304846,159094)*(Q//10**6)
        target=D(3463,8914)*(Q//10**4)
        normal=D(42,91)*(Q//100)
    else:
        c=D(2881293,211385)*(Q//10**6)
        target=D(1685,8977)*(Q//10**4)
        normal=D(25,97)*(Q//100)
    radius=D(6*(Q//100))
    assert 3*(c.x-radius.x)**2-(c.y+radius.x)**2>4*n*Q**2
    assert c.y>radius.x
    # Four rational quarter circles, subdivided at t=j/s on [0,1].
    margin=Q
    peak=err=0
    for j in range(s):
        x=2*s;y=2*j+1;d=x*x+y*y
        u=D((x*x-y*y)*Q//d,2*x*y*Q//d,up(Q,s)+2)
        for rot in range(4):
            L=c+u*radius
            g,E=inspect(n,L,counts)
            normal_arc=normal*u*u
            dot=(g-target)*normal_arc.conj()
            margin=min(margin,dot.x-dot.r-mul(E,abs(normal_arc)))
            peak=max(peak,abs(g)+E)
            err=max(err,E)
            u=D(-u.y,u.x,u.r)
    print('circle pieces',4*s,'margin floor',margin,'density ceiling',peak,'error ceiling',err,flush=True)
    assert margin>0
    assert peak<(97 if n==3 else 94)*(Q//100)
    return c

def access(n,c,counts):
    # Vertical segment from top of circle. For Im(lambda)>=8 the spectral
    # estimate |g| <= 2 sqrt(n)/8 applies.
    start=c.y+6*(Q//100)
    peak=0
    nsteps=0
    while start<8*Q:
        width=start//260
        g,E=inspect(n,D(c.x,start+width,width),counts,True)
        peak=max(peak,abs(g)+E)
        nsteps+=1
        start+=2*width
    print('access pieces',nsteps,'density ceiling',peak)
    assert peak<(97 if n==3 else 94)*(Q//100)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Use assertions.')
    for n,kind in [(3,'hex'),(4,'min')]:
        counts=returns(n,kind,8 if n==3 else 7)
        print('n',n,'base',kind,'units',Q,'counts',counts,flush=True)
        c=circle(n,counts)
        access(n,c,counts)

