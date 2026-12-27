"""One entry point for the archived replay and the additional contour checks."""
import argparse
import ast
import re
import subprocess
import sys
from fractions import Fraction
from math import ceil
from pathlib import Path

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "audit"


def compare_polynomials(table):
    """Use the second audit implementation's log as a regression expectation."""
    rows = {}
    for line in (AUDIT / "dim26_secondopinion" / "walks.log").read_text().splitlines():
        if "polynomial" in line:
            length = int(line.split()[0])
            if length >= 6:
                coefficients = ast.literal_eval(line.split("polynomial ")[1])
                assert len(coefficients) == length
                rows[length // 2] = {j: v for j, v in enumerate(coefficients) if v}
    assert table == rows, "A bivariate return polynomial differs from the audit"


def compare_projection(graph, table):
    """Cross-check the Lean targets with integer-coordinate half walks."""
    from checks.walks import FOUR, LIFT, FIVE
    name = {FOUR: "four", LIFT: "lift", FIVE: "five"}[graph]
    source = (ROOT / "lean" / "Virial" / f"Table{name.title()}.lean").read_text()
    rows = re.search(rf"def {name}Rows\b[^=]*=\s*(\[.*?\]\])", source, re.S)
    assert rows, f"Missing {name} rows"
    direct = [[table.get(m, {}).get(t, 0)
               for t in range(2*m if graph.split_turns else 1)]
              for m in range(1, graph.depth+1)]
    assert ast.literal_eval(rows[1]) == direct, f"{name} return coefficient mismatch"
    norm = re.search(rf"collision {name} \(base {graph.block}\) {graph.depth} = (\d+)", source)
    assert norm and int(norm[1]) == 2*graph.block*graph.squares, f"{name} half-walk norm mismatch"
    print(f"{name} projected coefficients and half-walk norm agree with direct counts.", flush=True)


def compare_return_rounding(graph, table):
    """Check ceiling divisions at zero, unequal weights and the convergence boundary."""
    from checks.error import Q, Subdivide, returns
    k, h = 2*graph.block, graph.depth
    limit = (Q-1)//(k-1)
    for opposite, same in [(0, 0), (0, Q//16), (Q//12, Q//15), (Q//23, limit), (limit, Q//11)]:
        b = Fraction(max(opposite, same), Q)
        o, s = (Fraction(opposite, Q), Fraction(same, Q)) if graph.split_turns else (b, b)
        short = sum(ceil(Q * sum(c * o**i * s**(2*m-1-i) for i, c in row.items()))
                    for m, row in table.items())
        tail = k*graph.squares * b**(2*h-1) * (k-1) * b**2 / (1 - ((k-1)*b)**2)
        assert returns(graph, opposite, same) == short + ceil(Q*tail)
    try:
        returns(graph, 0, limit+1)
    except Subdivide:
        return
    raise AssertionError("Accepted a nonconvergent half-walk tail")


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10+ with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    subset = parser.add_mutually_exclusive_group()
    subset.add_argument("--core", action="store_true",
                        help="verify the three low-dimensional examples using Python only")
    subset.add_argument("--new", action="store_true",
                        help="run the additional contour implementation and regression tests only")
    args = parser.parse_args()

    if not args.new:
        mode = ["--small"] if args.core else []
        subprocess.run([sys.executable, "-B", "replay.py", *mode], cwd=AUDIT, check=True)
    from checks.contours import verify
    from checks.reference import check_cover
    from checks.walks import EXAMPLES, FOUR, count
    from checks.selftest import test
    from checks.first_return import test as first_return_test
    from checks.canonical import test as canonical_test
    test()
    print("Arithmetic, graph and winding controls passed.", flush=True)
    canonical_test()
    first_return_test()
    print("Internal paths, grandchild caps and all oriented six-step returns passed.", flush=True)
    for graph in EXAMPLES:
        table = count(graph)
        compare_projection(graph, table)
        compare_return_rounding(graph, table)
        if graph == FOUR:
            compare_polynomials(table)
            print("All four-dimensional return polynomial coefficients agree.", flush=True)
        verify(graph, check_cover)
    print("All three additional contour certificates passed.", flush=True)


if __name__ == "__main__":
    main()
