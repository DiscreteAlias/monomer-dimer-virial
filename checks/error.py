"""Bound the change of density caused by first visits to an old block."""
from .disks import Disk, ONE, Q, ceil_div, decimal_point, enclose, mul, ratio, sq
from .walks import FOUR, LIFT, count


class Subdivide(Exception):
    """A contour disk is too wide for one of the required strict bounds."""


def returns(graph, opposite, same):
    k, h = 2*graph.block, graph.depth
    b = max(opposite, same)
    if (k-1)*b >= Q:
        raise Subdivide
    if not graph.split_turns:
        opposite = same = b
    total = 0
    for m, poly in count(graph).items():
        length = 2*m-1
        numerator = sum(c*opposite**i*same**(length-i) for i, c in poly.items())
        total += ceil_div(numerator, Q**(length-1))
    # Drop both joints in a walk split into lengths h, 2j, h.
    v = ((k-1)*b)**2
    return total + ceil_div(k*graph.squares*b**(2*h-1)*v,
                            Q**(2*h-2)*(k-1)*(Q**2-v))


def residuals(graph, lam, h):
    """Each output is (upper bound for |c|, upper bound for v, ordinary)."""
    n = graph.block
    alpha, beta = {
        FOUR: ((420, -100), (100, -50)),
        LIFT: ((380, -110), (74, -107)),
    }.get(graph, ((350, -140), (64, -58)))
    a, b = decimal_point(*alpha), decimal_point(*beta)
    upper = ceil_div(Q**2, 2*(lam.y-lam.r))
    lower = Q**2 // (2*(lam.y+lam.r))
    center = (upper + lower)//2
    shift = Disk(0, center, upper-center)  # i/(2 Im lambda)

    # The bridge is missing.
    yield abs(h+shift*(h*h)), mul(upper, sq(abs(h))), True
    p, w = h-a, lam*b-a
    for k in range(n+1):
        # In the exception only the initial site has been used in this block.
        cases = [(n*k, True)]
        if graph.split_turns:
            cases = []
            if k <= n-1:
                cases.append(((n-1)*k, True))
            if k in (n-1, n):
                cases.append((k*(n if k == n-1 else n-1), False))
        r = lam*a-ONE-b*k
        base = p+a*r+b*w*k
        for t, ordinary in cases:
            c = base + shift*(p*p + r*r + w*w*k + b*b*t)
            v = mul(upper, sq(abs(p))+sq(abs(r))+k*sq(abs(w))+t*sq(abs(b)))
            yield abs(c), v, ordinary


def turn_rates(n, h, internal):
    """Scaled values in the field order of Virial.Grid.Rates."""
    modulus = [0, 0]
    phase = [Disk(0), Disk(0)]
    path = ONE
    ways = 1
    for j, b in enumerate(internal, 1):
        path = path*b
        ways *= n-j//2
        modulus[j % 2] += ways*sq(abs(path))
        phase[j % 2] = phase[j % 2] + path*path*ways
    z = sum(modulus)
    hh = sq(abs(h))
    a = mul(hh, z)
    if a >= Q:
        raise Subdivide
    prefix = ratio(Q+z, Q-a)

    def weighted(weights):
        same = ceil_div(mul(hh, weights[0]), n-1)
        opposite = ceil_div(mul(hh, weights[1]), n)
        return opposite, same

    return z, a, prefix, *weighted(modulus), *weighted(list(map(abs, phase)))


def image(graph, lam, access=False):
    """One disk enclosing the density of the actual graph over the parameter disk."""
    if lam.y <= 2*lam.r:
        raise Subdivide
    n = graph.block
    root, h, internal = enclose(n, lam)
    _, _, prefix, o, s, u, v = turn_rates(n, h, internal)
    hh = sq(abs(h))
    positive = returns(graph, o, s)
    if graph.split_turns:
        costs = list(residuals(graph, lam, h))
        c_max = max(c for c, v, ordinary in costs)
        v0 = max(v for c, v, ordinary in costs if ordinary)
        v1 = max(v for c, v, ordinary in costs)
        bound = mul(v1 + mul(prefix-Q, v0), positive)
        bound += mul(mul(prefix, c_max), returns(graph, u, v))
    else:
        if access:
            cost = abs(h) + ratio(Q+hh, lam.y-lam.r)
        else:
            cost = max(c+v for c, v, ordinary in residuals(graph, lam, h))
        bound = mul(mul(prefix, cost), positive)
    error = mul(mul(abs(lam), sq(abs(root))), bound)
    reference = ONE - lam*root
    return Disk(reference.x, reference.y, reference.r+error)
