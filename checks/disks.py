"""Small outward-rounded disk arithmetic and a verified Green function enclosure."""
from dataclasses import dataclass
from math import isqrt

Q = 10**18
EPS = Q // 10**11


def ceil_div(x, y):
    assert x >= 0 and y > 0
    return -(-x // y)


def mul(x, y):
    assert x >= 0 and y >= 0
    return ceil_div(x*y, Q)


def sq(x):
    return mul(x, x)


def ratio(x, y):
    return ceil_div(x*Q, y)


@dataclass(frozen=True, slots=True)
class Disk:
    """All three integers are in units of 1/Q."""
    x: int
    y: int = 0
    r: int = 0

    def __add__(self, other):
        return Disk(self.x+other.x, self.y+other.y, self.r+other.r)

    def __sub__(self, other):
        return Disk(self.x-other.x, self.y-other.y, self.r+other.r)

    def __mul__(self, other):
        if isinstance(other, int):
            return Disk(self.x*other, self.y*other, self.r*abs(other))
        # The first product includes the product of the two radii.
        radius = mul(abs(self), other.r) + mul(other.norm()+1, self.r) + 2
        return Disk((self.x*other.x-self.y*other.y)//Q,
                    (self.x*other.y+self.y*other.x)//Q, radius)

    def norm(self):
        return isqrt(self.x**2 + self.y**2)

    def __abs__(self):
        return self.norm() + 1 + self.r


ONE = Disk(Q)


def decimal_point(x, y, places=3):
    assert Q % 10**places == 0
    return Disk(x, y) * (Q // 10**places)


def enclose(n, lam):
    """A proposal only has to satisfy a finite list of rational inequalities.

    No choice among polynomial roots or rate of fixed-point iteration is assumed.
    """
    z = complex(lam.x/Q, lam.y/Q)
    h = 1/z
    b = [0j] * (2*n+1)
    for _ in range(120):
        previous = h
        for j in range(2*n-1, 0, -1):
            b[j] = 1/(z-h-(n-(j+1)//2)*b[j+1])
        h = 1/(z-n*b[1])
        if abs(h-previous) < 1e-15:
            break

    def proposal(v):
        return Disk(round(v.real*Q), round(v.imag*Q))

    def certify(v, children):
        # Check |1/v + sum(children) - center(lam)| < EPS/Q exactly.
        assert v.y < 0 and v.r == children.r == 0
        den = v.x**2 + v.y**2
        dx = v.x*Q**2 + (children.x-lam.x)*den
        dy = -v.y*Q**2 + (children.y-lam.y)*den
        if dx*dx + dy*dy >= (EPS*den)**2:
            raise ArithmeticError("Inadequate proposal for the reference tree")
        # Flux bound and the resolvent identity in docs/analysis.md.
        radius = ceil_div((-v.y)*(EPS+lam.r), lam.y-lam.r-2*EPS)
        return Disk(v.x, v.y, radius)

    root = proposal(1/(z-h-n*b[1]))
    bridge = proposal(h)
    internal = [proposal(v) for v in b]
    return (certify(root, bridge + internal[1]*n),
            certify(bridge, internal[1]*n),
            [certify(internal[j], bridge + internal[j+1]*(n-(j+1)//2))
             for j in range(1, 2*n)])
