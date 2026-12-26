"""Small positive and negative controls, separate from the archived checks."""
from fractions import Fraction

from .contours import winding
from .disks import Disk, Q, ceil_div, decimal_point, enclose
from .error import Subdivide, returns
from .walks import EXAMPLES, FOUR, step


def test():
    # Exact disk multiplication encloses the product even with both radii nonzero.
    a = Disk(-Q//7, Q//11, 837)
    b = Disk(Q//23, -Q//9, 152)
    c = a*b
    for u, v in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        ax, ay = a.x+u*a.r, a.y+v*a.r
        bx, by = b.x-v*b.r, b.y+u*b.r
        dx = Fraction(ax*bx-ay*by, Q) - c.x
        dy = Fraction(ay*bx+ax*by, Q) - c.y
        assert dx*dx + dy*dy <= c.r*c.r

    # The width of this test loop covers its joins but keeps out the origin.
    loop = [Disk(x, y, 8) for x, y in [(10, 0), (0, 10), (-10, 0), (0, -10)]]
    for path, expected in [(loop, 1), (loop[::-1], -1), (loop*2, 2)]:
        assert winding(path, Disk(0)) == expected
    assert winding(loop, Disk(30)) == 0
    for bad in (loop[:3], [Disk(0, 0, 2)]+loop[1:]):
        try:
            winding(bad, Disk(0))
        except AssertionError:
            pass
        else:
            raise AssertionError("Accepted an invalid chain of image disks")
    try:
        returns(FOUR, ceil_div(Q, 5), 0)
    except Subdivide:
        pass
    else:
        raise AssertionError("Accepted a nonconvergent tail")

    for graph in EXAMPLES:
        n = graph.block
        initial = (0,) * (2*n + 2)
        for i in range(2*n):
            white = step(graph, initial, i, 1)
            for j in range(2*n):
                black = step(graph, white, j, -1)
                for c in range(2*n):
                    assert step(graph, step(graph, black, c, 1), c, -1) == black
        root, bridge, internal = enclose(n, decimal_point(2305, 210))
        assert len(internal) == 2*n-1
        assert all(d.y+d.r < 0 for d in [root, bridge, *internal])
