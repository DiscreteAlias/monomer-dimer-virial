"""Direct uniformized series, angular moment tail and scalar radial test.
All the acceptance tests are integer or rational. Run without -O."""
from fractions import Fraction as F

def density(n,N):
    # z=v/(1-nv)^2. Each row lists the available states with repetition.
    # T_j has walked j local edges, E arrives by an exterior edge.
    E=2*n
    rows=[[E]+[1]*n]+[[E]+[j+1]*(n-(j+1)//2) for j in range(1,E)]+[[1]*n]
    R=[[1] for _ in rows]
    d=[[1] for _ in rows]
    for k in range(1,N+1):
        f={1:-2*n,2:n*n}.get(k,0)
        for a,adj in enumerate(rows):
            d[a].append(f+sum(R[b][k-1] for b in adj))
            R[a].append(f-sum(d[a][i]*R[a][k-i] for i in range(1,k+1)))
    return [0]+[-c for c in R[0][1:]]


def series_witness(n,C):
    # In v=u/n, z=v/(1-nv)^2. J_j=(n+1)^(j+1) [v^j](v/p).
    m,t=(83,55) if n==3 else (45,25)
    D=n+1
    assert C[1]==D
    J=[1]
    for j in range(1,m):
        J.append(-sum(C[i+1]*D**(i-1)*J[j-i] for i in range(1,j+1)))
    # Keep multiplying (1+nv)/(1-nv) by v/p and extract successive diagonals.
    L=[1]+[2*(n*D)**j for j in range(1,m)]
    B={}
    for j in range(1,m):
        L=[sum(L[i]*J[k-i] for i in range(k+1)) for k in range(m)]
        B[j+1]=F(L[j],D**(2*j))
    assert B[2]==F(2*D-1,D)
    assert all(B[i]>0 for i in range(2,m)) and B[m]<0
    assert all(B[i]<2 for i in range(2,t)) and B[t]>2
    print('first negative entropy',t,(2-B[t])/(2*t*(t-1)))
    print('first negative virial',m,B[m]/(2*m))

def radial(C,n,x,y,cap):
    # Q(t)=|P(t w)|^2. Lower bound Q(1)-Q(t) by a quadratic in 1-t.
    N=len(C)-1
    b=n*10**7
    X,Y=1,0
    B=[]
    for j,c in enumerate(C):
        f=c*b**(N-j)
        B.append((X*f,Y*f))
        X,Y=x*X-y*Y,x*Y+y*X
    Q=[0]*(2*N+1)
    for i,(a,d) in enumerate(B):
        for j,(e,f) in enumerate(B):
            Q[i+j]+=a*e+d*f
    den=b**(2*N)
    A=[-sum((k-j-1)*Q[k] for k in range(j+2,len(Q))) for j in range(2*N-1)]
    assert 5*(A[0]+sum(min(0,z) for z in A[1:]))>4*den
    q=F(sum(Q),den)
    slope=F(sum(i*a for i,a in enumerate(Q)),den)
    assert q+F(5,16)*slope*slope<cap*cap
    def val2(j):
        assert j in (1,2)
        vals=[sum((k if j==1 else k*(k-1))*v[i] for k,v in enumerate(B)) for i in (0,1)]
        return F(vals[0]**2+vals[1]**2,den)*F(10**14,x*x+y*y)**j
    assert val2(1)<F(3,10**6)**2
    assert val2(2)>11**2


def check(n,N,changed):
    D=n+1
    x,y=(1043153,8782854) if n==3 else (-273044,8587613)
    r=F(886 if n==3 else 861,1000)
    delta=F(1,1000 if changed else 10**6)
    eps=F(1,100000) if changed else F(0)
    if changed:
        cap=F('0.95181' if n==3 else '0.9134')
        rho=F('0.952' if n==3 else '0.914')
    else:
        cap=F('0.951798996' if n==3 else '0.913380192')
        rho=F('0.95179901' if n==3 else '0.913380193')
    print('D N epsilon',D,N,eps)
    C=density(n,N)
    if not changed:series_witness(n,C)
    radial(C,n,x,y,cap)
    W=[F(a,n**i) for i,a in enumerate(C)]
    H=[1]+[2-W[i]-2*sum(W[:i]) for i in range(1,N+1)]
    assert max(map(abs,H))<=2
    assert abs(H[N]-W[N])<3
    M=64
    fejer=sum((M-i)*H[i] for i in range(M))/M**2
    assert 0<=fejer<F(17,1000)
    assert 1-fejer-eps>rho
    for j,limit in enumerate([3,8,60,800]):
        assert sum(abs(v)*r**k for k,v in enumerate(W))<limit
        W=[k*v for k,v in enumerate(W)][1:]
    # On radial access and disk, Re u >= -.03, |1+u|>=.97.
    assert F(x,10**7)-delta>F(-3,100)
    assert F(x*x+y*y,10**14)<(r-delta)**2
    assert 1+F(12,100)/F(97,100)**2<F(11,10)**2
    assert 2/F(97,100)**2<F(22,10)
    assert 3/F(97,100)<F(31,10) and 3/F(97,100)**2<F(33,10)
    # At upper-half points on the segment and disk |u|/Im u < 1.02.
    assert F(y,10**7)-delta>F(85,100)
    assert 1+(F(abs(x),10**7)+delta)**2/F(85,100)**2<F('1.02')**2
    assert F('1.02')*(1+F(6,100)+r*r)/(1-r*r)<9
    assert 81*(1+r)/F(85,100)**2<220
    k=N+1
    t=2*r**k/(1-r)
    t1=2*k*r**(k-1)/(1-r)+t/(1-r)
    tail=F(11,10)*t+F(31,10)*r**k
    deriv=F(11,10)*t1+F(22,10)*t+F(31,10)*k*r**N+F(33,10)*r**k
    # Compare bad roots directly with P. |P|<1 on access region.
    base=cap+delta*F(3,10**6)+30*delta**2
    assert base<1
    value=base+tail+eps*10
    error=F(3,10**6)+400*delta**2+deriv+eps*(220+8)
    assert value<rho and error<11*delta
    print('strict upper radius',rho,'checks OK')
    print('tail x 10^12 rounded up',-(-tail*10**12//1),'derivative tail x 10^12 rounded up',-(-deriv*10**12//1))
    print('margin times 10^12 rounded down', (rho-value)*10**12//1,(11*delta-error)*10**12//1)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions.')
    for n in (3,4):
        check(n,180,False)
        check(n,108 if n==3 else 88,True)

