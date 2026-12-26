"""Count possible returns by joining two nonbacktracking half walks.

The state group is stored as tuples of integers. No hash or floating-point
comparison is used to decide geometric equality.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from typing import NamedTuple


class Graph(NamedTuple):
    block: int        # n in K_(n,n)
    dimension: int
    depth: int
    split_turns: bool
    totals: tuple
    squares: int      # sum of squares of endpoint multiplicities / (2n)


FOUR = Graph(3, 4, 8, True, (32, 216, 4660, 86080, 1646820, 32567432), 53209397)
LIFT = Graph(3, 6, 8, False, (5, 68, 952, 15165, 245430, 4212192), 5717037)
FIVE = Graph(4, 6, 7, False, (42, 816, 23748, 716322, 23245902), 28985239)
EXAMPLES = (FOUR, LIFT, FIVE)


def step(graph, state, color, sign):
    """A_i then B_i are numbered 0 through 2n-1. Sign +1 starts on black."""
    n = graph.block
    pos = list(state)
    if graph == LIFT:
        layer = (sum(pos[:n]) - int(sign < 0 and color < n)) % 3
        a, b = ((1, 0), (0, 1), (-1, -1))[(layer + color) % 3]
        direction = sign if color < n else -sign
        pos[-2] += direction * a
        pos[-1] += direction * b
    pos[color] += sign
    # Kill the first coefficient using the difference of the two half sums.
    if color == 0:
        for j in range(2*n):
            pos[j] -= sign if j < n else -sign
    return tuple(pos)


def direct_six(graph):
    """Small separate check on all words of length six starting with 0."""
    n = graph.block
    result = Counter()
    for tail in product(range(2*n), repeat=5):
        w = (0,) + tail
        if any(a == b for a, b in zip(w, tail)) or (graph.split_turns and w[-1] == 0):
            continue
        sums = [0] * (2*n)
        y = [0, 0]
        for j, c in enumerate(w):
            d = (-1)**j
            x = sum(sums[:n])
            sums[c] += d
            if d < 0:
                x = sum(sums[:n])
            if graph == LIFT:
                u, v = ((1, 0), (0, 1), (-1, -1))[(x+c) % 3]
                y[0] += d * (-1)**(c//n) * u
                y[1] += d * (-1)**(c//n) * v
        if len(set(sums[:n])) == len(set(sums[n:])) == 1 and y == [0, 0]:
            t = sum(a//n != b//n for a, b in zip(w, tail))
            result[t if graph.split_turns else 0] += 1
    return dict(result)


@lru_cache(maxsize=None)
def count(graph):
    """polynomials[m][i] counts length 2m words with i opposite-half turns.

    For the two unweighted cases all words are put in the same bin.
    """
    n, k = graph.block, 2*graph.block
    origin = (0,) * (k + (2 if graph == LIFT else 0))
    layer = {origin: {(-1, False, 0): 1}}
    polynomials = {}
    for m in range(1, graph.depth+1):
        new = defaultdict(Counter)
        for state, entries in layer.items():
            for c in range(k):
                dest = step(graph, state, c, (-1)**(m+1))
                rows = new[dest]
                for (last, first_zero, turns), number in entries.items():
                    if c == last:
                        continue
                    first = (c == 0) if m == 1 else first_zero
                    changed = graph.split_turns and m > 1 and c//n != last//n
                    rows[c, first, turns + changed] += number
        layer = new
        assert sum(sum(row.values()) for row in layer.values()) == k*(k-1)**(m-1)
        poly = Counter()
        for row in layer.values():
            for (a, first, i), left in row.items():
                if not first:
                    continue
                for (b, other_first, j), right in row.items():
                    if a == b or (graph.split_turns and other_first):
                        continue
                    across = graph.split_turns and a//n != b//n
                    poly[i+j+across] += left * right
        if m < 3:
            assert not poly
        else:
            assert sum(poly.values()) == graph.totals[m-3], (graph, m, poly)
            polynomials[m] = dict(sorted(poly.items()))
    assert polynomials[3] == direct_six(graph)
    assert sum(sum(row.values())**2 for row in layer.values()) == k*graph.squares
    return polynomials


if __name__ == "__main__":
    for example in EXAMPLES:
        print("degree", example.block+1, "dimension", example.dimension)
        print(count(example))
        print("squared endpoint sum", 2*example.block*example.squares)
