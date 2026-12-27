"""Proof by winding of the image of a rectangle or circle. All units are 1/Q."""
from .disks import Q, Disk, ceil_div, decimal_point as pt
from .error import Subdivide, image
from .walks import EXAMPLES, FOUR, LIFT, FIVE


# (target, modulus cutoff, required clearance)
SPECS = {
    FOUR: (pt(3495, 9000, 4), 9932*Q//10000, 15*Q//10000),
    LIFT: (pt(3463, 8914, 4), 97*Q//100, Q//10000),
    FIVE: (pt(1685, 8977, 4), 94*Q//100, Q//10000)
}


def line(a, b):
    assert a.x == b.x or a.y == b.y

    def segment(i, m):
        # Subinterval [i/m, (i+1)/m]. Include two units for rounding.
        dx, dy = b.x-a.x, b.y-a.y
        return Disk(a.x+((2*i+1)*dx)//(2*m), a.y+((2*i+1)*dy)//(2*m),
                    2+ceil_div(abs(dx)+abs(dy), 2*m))
    return segment


def quarter(c, radius, rotation):
    def arc(i, m):
        # Rational parametrization with speed at most two on [0,1].
        a, b = 2*m, 2*i+1
        den = a*a + b*b
        x, y = (a*a-b*b)*radius//den, 2*a*b*radius//den
        for _ in range(rotation):
            x, y = -y, x
        return Disk(c.x+x, c.y+y, 2+ceil_div(radius, m))
    return arc


def contour(graph):
    if graph == FOUR:
        corners = [pt(2218, 116), pt(2392, 116), pt(2392, 210), pt(2218, 210)]
        boundary = [line(corners[j-1], corners[j]) for j in range(4)]
        top = pt(2305, 210)
        xmin = corners[0].x
    else:
        c = pt(2304846, 159094, 6) if graph == LIFT else pt(2881293, 211385, 6)
        r = 6*Q//100
        assert c.y > r
        boundary = [quarter(c, r, j) for j in range(4)]
        top = Disk(c.x, c.y+r)
        xmin = c.x-r
    assert xmin > 0 and 3*xmin**2 - top.y**2 > 4*graph.block*Q**2
    return boundary, line(top, Disk(top.x, 8*Q))


def cover(graph, segment, access=False, i=0, m=1):
    """Retain the dyadic address and input disk as well as the output."""
    target, cutoff, gap = SPECS[graph]
    lam = segment(i, m)
    try:
        g = image(graph, lam, access)
        if abs(g) < cutoff and (access or (g-target).norm() > g.r+gap):
            yield i, m, lam, g
            return
    except Subdivide:
        pass
    if m >= 2**22:
        raise ArithmeticError(f"Insufficient margins for {graph} at {lam}")
    yield from cover(graph, segment, access, 2*i, 2*m)
    yield from cover(graph, segment, access, 2*i+1, 2*m)


def certify(graph, segment, access=False, i=0, m=1):
    for _, _, _, g in cover(graph, segment, access, i, m):
        yield g


def winding(disks, target):
    # Every curve piece lies in a convex disk excluding the target. Neighbors
    # intersect at their shared endpoint. Each center-to-center segment lies
    # inside the union of its two disks. See the homotopy in docs/analysis.md.
    loop = [d-target for d in disks]
    turns = 0
    for a, b in zip(loop, loop[1:]+loop[:1]):
        assert a.norm() > a.r
        assert (a.x-b.x)**2+(a.y-b.y)**2 <= (a.r+b.r)**2
        cross = a.x*b.y-b.x*a.y
        if a.y <= 0 < b.y and cross > 0:
            turns += 1
        elif b.y <= 0 < a.y and cross < 0:
            turns -= 1
    return turns


def rectangle_cuts(sides, target):
    """Distance to each forbidden ray, independently of the polygon winding."""
    from math import isqrt

    # West, lower left, lower right, eastern low and high, north.
    # Sign +1 means log(w), -1 means log(-w) up to an additive constant.
    pieces = ((1, 1), (-1, 1), (1, -1), (-1, -1))
    ray_gaps = []
    switches = [[], [], [], []]
    for j, rows in enumerate(sides):
        for i, m, _, disk in rows:
            v = disk - target
            for half, sign in enumerate(pieces[j]):
                if 2*i <= (half+1)*m and half*m <= 2*(i+1):
                    # Orthogonal projection to the negative real ray after rotation.
                    d = isqrt(max(sign*v.x, 0)**2 + v.y**2)
                    ray_gaps.append(d-v.r)
            if j == 1 and i == 0:
                switches[0].append(v.y-v.r)
            if j in (1, 2) and 2*i <= m <= 2*(i+1):
                switches[j].append((-v.y if j == 1 else v.y)-v.r)
            if j == 3 and i+1 == m:
                switches[3].append(-v.y-v.r)
    assert len(sides) == 4 and min(ray_gaps) > 0
    assert all(values and min(values) > 0 for values in switches)
    print("Rectangle cuts: ray clearance", min(ray_gaps),
          "switch clearances", *(min(v) for v in switches), "scale", Q, flush=True)


def verify(graph, check_cover=None):
    boundary, entry = contour(graph)
    target, cutoff, gap = SPECS[graph]
    segments = [list(cover(graph, f)) for f in boundary] + [list(cover(graph, entry, True))]
    if check_cover is not None:
        check_cover(graph, segments)
    disks = [item[3] for part in segments[:-1] for item in part]
    access = [item[3] for item in segments[-1]]
    assert max(map(abs, disks+access)) < cutoff
    assert min((d-target).norm()-d.r for d in disks) > gap
    assert 4*graph.block*Q**2 < 64*cutoff**2  # height >= 8
    assert winding(disks, target) == 2
    if graph == FOUR:
        rectangle_cuts(segments[:4], target)
        assert winding(disks[::-1], target) == -2
    print("degree", graph.block+1, "dimension", graph.dimension,
          "boundary/access pieces", len(disks), len(access), "winding 2", flush=True)
    print("  density upper", max(map(abs, disks+access)), "boundary clearance lower",
          min((d-target).norm()-d.r for d in disks), "scale", Q, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for example in EXAMPLES:
        verify(example)
