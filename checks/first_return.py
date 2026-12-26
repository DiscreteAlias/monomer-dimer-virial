"""Exact small controls for the first-return argument.

Use direct simplex coordinates, independent of the half-walk state
normalization. Each port is a number in range(2*n).
"""
from collections import Counter
from functools import lru_cache


def passages(n, path):
    """Internal simple paths, including the length-zero passage."""
    yield path
    opposite = 0 if path[-1] >= n else n
    for i in range(opposite, opposite+n):
        if i not in path:
            yield from passages(n, path+(i,))


def block_check(n):
    expected = (1, 3, 4, 6, 4) if n == 3 else (1, 4, 9, 24, 36, 48, 36)
    ordinary, immediate = set(), set()
    for i in range(2*n):
        counts = Counter()
        for path in passages(n, (i,)):
            if len(path) > 1:
                counts[len(path)-1, path[-1]] += 1
            for new in range(2*n):
                if new in path:  # Missing child.
                    continue
                # The new arrival's bridge goes back to the parent.
                children = [j for j in range(2*n)
                            if j//n != new//n and j not in path]
                k = len(children)
                # Let every one of their bridges remain available.
                total = 0
                for j in children:
                    total += 1 + sum(x//n != j//n and x != new and x not in path
                                     for x in range(2*n))
                assert total <= n*k
                if n == 3:
                    if len(path) == 1:
                        immediate.add((k, total))
                    else:
                        assert k <= 2 and total <= 2*k
                        ordinary.add((k, 2*k))
        for j in range(2*n):
            for length, count in enumerate(expected, 1):
                reachable = i != j and (i//n != j//n) == bool(length % 2)
                assert counts[length, j] == (count if reachable else 0)
            if i == j:
                continue
            # Unit amplitudes with alternating squared phases. The two
            # channels must be summed in a different order.
            tally = sum(counts[l, j] for l in range(1, 2*n))
            signed = sum((-1)**(l//2)*counts[l, j] for l in range(1, 2*n))
            assert abs(signed) < tally
    if n == 3:
        assert ordinary == {(0, 0), (1, 2), (2, 4)}
        assert immediate == {(2, 6), (3, 6)}


def six_check(n, lift, expected):
    """All starting colors and sides, including every lift phase."""
    def shift(x, j, sign):
        return tuple(u + sign*((a == j) - (j == n-1)) for a, u in enumerate(x))

    @lru_cache(maxsize=16384)
    def cross(center, color):
        sign, phase, a, b, c = center
        half, j = divmod(color, n)
        if half:
            b = shift(b, j, sign)
        else:
            a = shift(a, j, sign)
        if lift:
            if sign < 0 and not half:
                phase = (phase-1) % 3
            c = shift(c, (phase+j) % 3, -sign if half else sign)
            if sign > 0 and not half:
                phase = (phase+1) % 3
        return -sign, phase, a, b, c

    def walk(path, last, first, turns, out):
        for color in range(2*n):
            if color == last:
                continue
            y = cross(path[-1], color)
            switches = turns + (last//n != color//n)
            if y == path[0]:
                assert len(path) == 6 and color != first
                out[switches] += 1
            elif len(path) < 6 and y not in path:
                walk(path+(y,), color, first, switches, out)

    zero = (0,)*(n-1)
    for sign in (1, -1):
        for phase in range(3 if lift else 1):
            root = sign, phase, zero, zero, zero
            for i in range(2*n):
                child = cross(root, i)
                assert cross(child, i) == root
                poly = Counter()
                walk((root, child), i, i, 0, poly)
                assert poly == expected, (n, lift, sign, phase, i, poly)
    cross.cache_clear()


def test():
    block_check(3)
    block_check(4)
    six_check(3, False, {0: 2, 3: 12, 4: 6, 5: 12})
    six_check(3, True, {0: 2, 5: 3})
    six_check(4, False, {0: 6, 3: 24, 4: 12})


if __name__ == "__main__":
    test()
