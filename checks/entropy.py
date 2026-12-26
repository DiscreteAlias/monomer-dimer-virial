"""Low-order check of the entropy normalization on all three path trees.

Run from the repository root with python3 -B -m checks.entropy.
This uses the center step map from walks.py. It builds the site path tree
directly and computes the two series without the coefficient identity.
"""
from fractions import Fraction

from .walks import EXAMPLES, LIFT, step


ORDER = 10


def density(graph):
    """Compute p(t) by recursive deletion with all sites on the path forbidden."""
    n = graph.block
    origin = (0,) * (2*n + 2*(graph == LIFT))
    seen = set()

    def vacancy(vertex, depth):
        if depth == 0:
            return [1]
        center, side, port = vertex
        seen.add(vertex)
        total = [0]*depth
        # Internal neighbors occupy the opposite half of the same block.
        first = 0 if port >= n else n
        adjacent = [(center, side, j) for j in range(first, first+n)]
        adjacent.append((step(graph, center, port, side), -side, port))
        for neighbor in adjacent:
            if neighbor in seen:
                continue
            for i, coefficient in enumerate(vacancy(neighbor, depth-1)):
                total[i] += coefficient
        seen.remove(vertex)
        # R = 1 / (1 + t * total). Each level determines one further term.
        result = [1]
        for j in range(depth):
            result.append(-sum(total[i]*result[j-i] for i in range(j+1)))
        return result

    return [0] + [-x for x in vacancy((origin, 1, 0), ORDER)[1:]]


def product(a, b, k):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(k+1)]


def compose(a, b, k):
    assert b[0] == 0
    result = [0]*(k+1)
    for i in reversed(range(k+1)):
        result = product(b, result, k)
        result[0] += a[i]
    return result


def log_unit(a, k):
    assert a[0] == 1
    series = [0] + [Fraction((-1)**(j+1), j) for j in range(1, k+1)]
    return compose(series, [0] + a[1:], k)


def coefficients(graph):
    degree = graph.block+1
    p = density(graph)
    assert p[1] == degree
    # Revert p(t) one term at a time, then integrate p(t)/(2t) and substitute.
    z = [0, Fraction(1, degree)] + [0]*(ORDER-1)
    for i in range(2, ORDER+1):
        z[i] = -Fraction(compose(p, z, i)[i], degree)
    assert compose(p, z, ORDER) == [0, 1] + [0]*(ORDER-1)
    pressure = [0] + [Fraction(p[i], 2*i) for i in range(1, ORDER+1)]
    m = compose(pressure, z, ORDER)
    # Subtract the elementary entropy directly. Combine singular logarithms
    # before expanding so the argument D*z(p)/p has constant term one.
    ratio_log = log_unit([degree*x for x in z[1:]], ORDER-1)
    h = [1, -1] + [0]*(ORDER-1)
    w = product(h, log_unit(h, ORDER), ORDER)
    a = [0] + [m[i] - Fraction(ratio_log[i-1], 2) + w[i] + Fraction(i == 1, 2)
               for i in range(1, ORDER+1)]
    return m, a


def test():
    for graph in EXAMPLES:
        degree = graph.block+1
        m, a = coefficients(graph)
        assert all(isinstance(x, (int, Fraction)) for x in m+a)
        assert m[:2] == [0, Fraction(1, 2)] and a[:2] == [0, 0]
        assert m[2] == Fraction(2*degree-1, 4*degree) and a[2] == Fraction(1, 4*degree)
        for i in range(2, ORDER+1):
            assert m[i] + (i-1)*a[i] == Fraction(1, i), (graph, i, m[i], a[i])
        print(f"Dimension {graph.dimension}, degree {degree}: orders 2 through {ORDER} passed."
              f"  m_2 = {m[2]}, a_2 = {a[2]}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    test()
