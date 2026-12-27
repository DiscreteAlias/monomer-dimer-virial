"""Standalone verification of the monomer-dimer sign theorem.
Use Python 3.10+ with assertions. All disks and scalar bounds have unit
1/Q. Integer arithmetic throughout, including the fixed-point search.
"""
from collections import defaultdict
from dataclasses import dataclass
from math import isqrt
import sys

Q = 10**24
EPS = Q // 10**14


def up(num, den=Q):
    assert num >= 0 and den > 0
    return (num + den - 1) // den


def times(*numbers):
    p = Q
    for x in numbers:
        p = up(p*x)
    return p


@dataclass(frozen=True)
class Ball:
    x: int
    y: int = 0
    r: int = 0

    def length(self):
        return 1 + isqrt(self.x*self.x+self.y*self.y)

    def __abs__(self):
        return self.length()+self.r

    def __add__(a, b):
        return Ball(a.x+b.x, a.y+b.y, a.r+b.r)

    def __neg__(a):
        return Ball(-a.x, -a.y, a.r)

    def __sub__(a, b):
        return a+(-b)

    def __mul__(a, b):
        if isinstance(b, int):
            return Ball(a.x*b, a.y*b, a.r*abs(b))
        return Ball((a.x*b.x-a.y*b.y)//Q, (a.x*b.y+a.y*b.x)//Q,
                    2+up(a.length()*b.r+a.r*abs(b)))


def pt(x, y, divisor=1000):
    assert Q % divisor == 0
    return Ball(x, y)*(Q//divisor)


unit = Ball(Q)
zero = Ball(0)
# half-size, lift, half-walk length, target, cutoff, clearance, trial pair
DATA = {
    "S3": (3, False, 8, pt(3495, 9000, 10000), 9932*Q//10000, 15*Q//10000,
           pt(420, -100), pt(100, -50)),
    "H":  (3, True, 8, pt(3463, 8914, 10000), 97*Q//100, Q//10000,
           pt(380, -110), pt(74, -107)),
    "S4": (4, False, 7, pt(1685, 8977, 10000), 94*Q//100, Q//10000,
           pt(350, -140), pt(64, -58))
}


def counts(name):
    """Enumerate half paths on the original center graph in simplex
    coordinates. Join paths with identical endpoints and different last
    edges. The first color of the first path is fixed at zero.
    """
    n, lift, depth = DATA[name][:3]
    sharp = name == "S3"
    degree = 2*n
    dims = 2*(n-1)+2*int(lift)
    start = (0,)*dims
    vectors = []
    for c in range(degree):
        v = [0]*dims
        for j in range(n-1):
            v[(c//n)*(n-1)+j] = int(c % n == j)-int(c % n == n-1)
        vectors.append(v)

    def move(p, c, sign):
        q = [x+sign*y for x, y in zip(p, vectors[c])]
        if lift:
            phase = sum((p if sign == 1 else q)[:2]) % 3
            dx, dy = ((1, 0), (0, 1), (-1, -1))[(phase+c) % 3]
            s = sign if c < n else -sign
            q[-2] += s*dx
            q[-1] += s*dy
        return tuple(q)

    rows = {}
    for m in range(1, depth+1):
        freq = defaultdict(lambda: defaultdict(int))

        def visit(p, j, first, last, t):
            if j == m:
                freq[p][first, last, t] += 1
                return
            for c in range(degree):
                if c != last:
                    visit(move(p, c, 1 if j % 2 == 0 else -1), j+1,
                          c if j == 0 else first, c,
                          t+int(sharp and j > 0 and c//n != last//n))
        visit(start, 0, -1, -1, 0)
        assert sum(sum(f.values()) for f in freq.values()) == degree*(degree-1)**(m-1)
        answer = [0]*(2*m if sharp else 1)
        for f in freq.values():
            for (first, end, t), u in f.items():
                if first != 0:
                    continue
                for (other, final, s), v in f.items():
                    if end != final and (not sharp or other != 0):
                        answer[t+s+int(sharp and end//n != final//n)] += u*v
        if m <= 2:
            assert sum(answer) == 0
        else:
            rows[2*m] = answer
    return rows, sum(sum(f.values())**2 for f in freq.values())


class Narrow(Exception):
    """A failed sufficient bound calls for subdivision."""


def reciprocal(v):
    den = v.x**2+v.y**2
    assert v.r == 0 and den
    return Ball(v.x*Q**2//den, -v.y*Q**2//den)


def forward(n, z):
    w = Ball(z.x, z.y)
    b = [zero for _ in range(2*n+1)]
    h = reciprocal(w)
    for _ in range(240):
        old = h
        for j in reversed(range(1, 2*n)):
            b[j] = reciprocal(w-h-b[j+1]*(n-(j+1)//2))
        h = reciprocal(w-b[1]*n)
        if abs(h-old) < 10**4:
            break
    root = reciprocal(w-h-b[1]*n)

    def enclosure(p, children):
        # |1 + p (children - w)| < epsilon |p|, cleared exactly.
        x, y = p.x, p.y
        a, d = children.x-w.x, children.y-w.y
        assert p.r == children.r == 0 and y < 0
        assert (Q*Q+x*a-y*d)**2+(x*d+y*a)**2 < EPS**2*(x*x+y*y)
        return Ball(x, y, up((-y)*(z.r+EPS), z.y-z.r-2*EPS))

    return (enclosure(root, h+b[1]*n), enclosure(h, b[1]*n),
            [enclosure(b[j], h+b[j+1]*(n-(j+1)//2)) for j in range(1, 2*n)])


def turns(n, h, b):
    mass, phase = [0, 0], [zero, zero]
    p = unit
    m = 1
    for j, u in enumerate(b, 1):
        p = p*u
        m *= n-j//2
        mass[j % 2] += m*times(abs(p), abs(p))
        phase[j % 2] += p*p*m
    Z = sum(mass)
    H = times(abs(h), abs(h))
    A = times(H, Z)
    if A >= Q:
        raise Narrow

    def per_port(a):
        return (up(H*a[1], n*Q), up(H*a[0], (n-1)*Q))
    return A, up(Q*(Q+Z), Q-A), per_port(mass), per_port(list(map(abs, phase)))


def word_bound(name, table, o, s):
    n, _, d = DATA[name][:3]
    k = 2*n
    b = max(o, s)
    v = ((k-1)*b)**2
    if v >= Q**2:
        raise Narrow
    rows, collision = table
    total = up(collision*(k-1)*b**(2*d+1), Q**(2*d-2)*(Q**2-v))
    for length, coeff in rows.items():
        if name != "S3":
            term = coeff[0]*b**(length-1)
        else:
            term = sum(a*o**j*s**(length-1-j) for j, a in enumerate(coeff))
        total += up(term, Q**(length-2))
    return total


def local(name, z, h):
    n, _, _, _, _, _, alpha, beta = DATA[name]
    lo = Q*Q//(2*(z.y+z.r))
    hi = up(Q*Q, 2*(z.y-z.r))
    mid = (hi+lo)//2
    shift = Ball(0, mid, hi-mid)
    # Missing bridge, then ordinary and exceptional present bridges.
    yield abs(h+shift*h*h), times(hi, abs(h), abs(h)), True
    if name == "S3":
        cases = [(k, 2*k, True) for k in (0, 1, 2)]+[(2, 6, False), (3, 6, False)]
    else:
        cases = [(k, n*k, True) for k in range(n+1)]
    for k, t, ordinary in cases:
        a, b, w = h-alpha, z*alpha-unit-beta*k, z*beta-alpha
        # (residual, trial value, multiplicity)
        sites = [(a, unit, 1), (b, alpha, 1), (w, beta, k), (-beta, zero, t)]
        center = sum(((u*v+shift*u*u)*j for u, v, j in sites), zero)
        scale = sum(j*abs(u)**2 for u, _, j in sites)
        yield abs(center), up(hi*scale, Q*Q), ordinary


def disk(name, table, z, access):
    if z.y <= z.r+2*EPS:
        raise Narrow
    n = DATA[name][0]
    g, h, b = forward(n, z)
    A, P, mass, phase = turns(n, h, b)
    W = word_bound(name, table, *mass)
    if name == "S3":
        costs = list(local(name, z, h))
        C = max(c for c, _, _ in costs)
        V = max(v for _, v, _ in costs)
        V0 = max(v for _, v, ordinary in costs if ordinary)
        B = times(V+times(P-Q, V0), W) + times(P, C, word_bound(name, table, *phase))
    else:
        if access:
            C = abs(h)+up(Q**2+abs(h)**2, z.y-z.r)
        else:
            C = max(c+v for c, v, _ in local(name, z, h))
        B = times(P, C, W)
    ref = unit-z*g
    return (Ball(ref.x, ref.y, ref.r+times(abs(z), abs(g), abs(g), B)),
            A, (2*n-1)*max(mass), (2*n-1)*max(phase) if name == "S3" else 0)


def curves(name):
    """Return five maps (j,m) -> ball on [j/m,(j+1)/m].
    The fifth map is the access segment to height eight.
    """
    def line(a, b):
        d = b-a
        assert not d.x*d.y

        def tile(j, m):
            return a+Ball((2*j+1)*d.x//(2*m), (2*j+1)*d.y//(2*m),
                          up(abs(d.x)+abs(d.y), 2*m)+2)
        return tile

    if name == "S3":
        vertices = [pt(2218, 210), pt(2218, 116), pt(2392, 116), pt(2392, 210)]
        boundary = [line(v, vertices[(j+1) % 4]) for j, v in enumerate(vertices)]
        top = pt(2305, 210)
        left = vertices[0].x
    else:
        center = (pt(2304846, 159094, 10**6) if name == "H" else
                  pt(2881293, 211385, 10**6))
        r = 6*Q//100
        assert center.y > r
        top, left = center+Ball(0, r), center.x-r

        def quarter(k):
            def tile(j, m):
                a, b = 2*m, 2*j+1
                den = a*a+b*b
                x, y = r*(a*a-b*b)//den, 2*r*a*b//den
                for _ in range(k):
                    x, y = -y, x
                return center+Ball(x, y, 2+up(r, m))
            return tile
        boundary = [quarter(k) for k in range(4)]
    assert left > 0 and 3*left**2-top.y**2 > 4*DATA[name][0]*Q**2
    return boundary+[line(top, Ball(top.x, 8*Q))]


def wind(loop):
    total = 0
    for u, v in zip(loop, loop[1:]+loop[:1]):
        assert u.x**2+u.y**2 > u.r**2
        assert (u.x-v.x)**2+(u.y-v.y)**2 <= (u.r+v.r)**2
        det = u.x*v.y-u.y*v.x
        if u.y <= 0 < v.y and det > 0:
            total += 1
        elif v.y <= 0 < u.y and det < 0:
            total -= 1
    return total


def certify(name):
    n, _, _, target, limit, gap, _, _ = DATA[name]
    table = counts(name)
    print(name, 'short rows', table[0], 'collision sum', table[1], flush=True)
    assert (n+1)*Q < 64*limit

    def cover(tile, access, j=0, m=1):
        try:
            out, A, rate, phase = disk(name, table, tile(j, m), access)
            g = out-target
            clearance = isqrt(g.x**2+g.y**2)-g.r
            if abs(out) < limit and (access or clearance > gap):
                yield j, m, out, clearance, A, rate, phase
                return
        except Narrow:
            pass
        assert m < 2**20
        yield from cover(tile, access, 2*j, 2*m)
        yield from cover(tile, access, 2*j+1, 2*m)

    pieces = [list(cover(tile, k == 4)) for k, tile in enumerate(curves(name))]
    for piece in pieces:
        assert piece[0][0] == 0 and piece[-1][0]+1 == piece[-1][1]
        assert all((a[0]+1)*b[1] == b[0]*a[1] for a, b in zip(piece, piece[1:]))
    boundary = sum(pieces[:4], [])
    rows = boundary + pieces[4]
    loop = [u[2]-target for u in boundary]
    turns = wind(loop)
    assert turns == 2 and wind(list(reversed(loop))) == -2
    print(name, 'piece sizes', list(map(len, pieces)), 'wind', turns,
          'max denominator', max(u[1] for u in rows))
    print('max A, mass ratio, phase ratio (0 = unused):',
          *(max(u[k] for u in rows) for k in (4, 5, 6)))
    print('max disk modulus, min boundary clearance:',
          max(abs(u[2]) for u in rows), min(u[3] for u in boundary), flush=True)
    return pieces


if __name__ == '__main__':
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit('Run Python 3.10+ with assertions enabled')
    print('Bounds are integers in units of 1 /', Q)
    for graph in DATA:
        certify(graph)
    print('All three certificates passed.')
