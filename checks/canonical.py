"""Small exact controls for the fixed-cardinality entropy proof."""
from itertools import combinations


def counts(edges, degree):
    """Direct enumeration, with trailing zeros for inaccessible sizes."""
    return [sum(len({x for e in matching for x in e}) == 2*k
                for matching in combinations(edges, k)) for k in range(degree+1)]


def check(n, edges):
    m = n//2
    a = counts(edges, m+1)
    assert (a[0], a[1], a[-1]) == (1, len(edges), 0)
    for x in range(n):
        reduced = [e for e in edges if x not in e]
        b = counts(reduced, m+1)
        neighbors = [y for e in edges if x in e for y in e if y != x]
        deleted = [counts([e for e in reduced if y not in e], m) for y in neighbors]
        for i in range(m+1):
            assert a[i+1] == b[i+1] + sum(c[i] for c in deleted)
            for j in range(i+1):
                assert b[i]*a[j] <= a[i]*b[j]
                assert a[i+1]*b[j] <= a[j+1]*b[i]

    # Center activity one, displacements +/- log(r). Clear all denominators.
    r = 64
    z = sum(a)
    low = [v*r**(m+1-j) for j, v in enumerate(a)]
    high = [v*r**j for j, v in enumerate(a)]
    for w in (low, a, high):
        assert sum(w) <= (n+1)*max(w)
        for i, v in enumerate(w):
            assert v >= min(max(w[:i+1]), max(w[i:]))
    brackets = 0
    for i, v in enumerate(a):
        left = sum(low) > (n+1)*z*r**(m+1-i)
        right = sum(high) > (n+1)*z*r**i
        if right:
            assert v > 0
        if left and right:
            brackets += 1
            assert v <= z <= v*r**n
    return brackets


def test():
    total = brackets = 0
    for n in range(6):
        edges = tuple(combinations(range(n), 2))
        for size in range(len(edges)+1):
            for subset in combinations(edges, size):
                brackets += check(n, subset)
                total += 1
    assert total == 1100 and brackets > 0
    assert counts(tuple((x, y) for x in range(4) for y in range(4, 8)), 4) == [1, 16, 72, 96, 24]
    print(f"Fixed-size controls passed on {total} labelled graphs with {brackets} two-sided brackets.",
          flush=True)


if __name__ == "__main__":
    test()
