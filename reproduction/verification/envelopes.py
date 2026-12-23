"""Dyadic sites and preparation bounds for the two closure arguments."""
from fractions import Fraction as F
from itertools import product


def scalar(a, b):
    return sum(x*y for x, y in zip(a, b))


def u(j):
    return F(1, 4)+(F(0) if j is None else F(1, 2**(j+4)))


def z(j):
    x = u(j)
    return x, (1-x)**2


def plus(x, d):
    return tuple(y+d for y in x)


def delta(j, s):
    return F(1, 2**(2*j+13+s))


def sites():
    comparisons = 0
    for j in range(36):
        lam = (2*(1-u(j)), F(1))
        min_gap = F(1, 2**(2*j+10))
        for i in list(range(36))+[None]:
            if i == j:
                continue
            gap = scalar(lam, z(i))-scalar(lam, z(j))
            assert gap == (u(j)-u(i))**2 >= min_gap
            for s in [0, 1, 3, 7, 25]:
                d = delta(j, s)
                assert d == 2*F(1, 2**(2*j+14+s))
                assert 0 < scalar(lam, plus(z(j), d/2))-scalar(lam, z(j))
                assert scalar(lam, plus(z(j), d/2)) < scalar(lam, plus(z(j), d))
                assert scalar(lam, plus(z(j), d)) < scalar(lam, z(i))
                assert all(0 < v < F(3, 4) for v in plus(z(j), d))
                comparisons += 1
    for m in range(32):
        for j in range(40):
            shift = (max(abs(a-b) for a, b in zip(z(j), z(None)))+delta(j, 0)
                     if j > m else delta(j, m))
            assert shift < F(1, 2**m)
    return comparisons


def distance(points, q):
    # Minimize max(0,p1-q1,p2-q2) on all segments, including singletons.
    ans = None
    for a, b in product(points, repeat=2):
        functions = [(F(0), F(0))]+[(x-z0, y-x) for x, y, z0 in zip(a, b, q)]
        times = [F(0), F(1)]
        for (r, s), (t, u0) in product(functions, repeat=2):
            if s != u0:
                v = (t-r)/(s-u0)
                if 0 <= v <= 1:
                    times.append(v)
        for v in times:
            value = max(x+d*v for x, d in functions)
            if ans is None or value < ans:
                ans = value
    return ans


def segments():
    # At a stopped site the known exposing normal proves the exact distance.
    # Truncating a site one step later halves it. The test point halfway
    # between two retained points also exercises the interior of a segment.
    pts = [plus(z(j), delta(j, j % 4)) for j in range(9)] + [z(None)]
    count = 0
    for i, (a, b) in enumerate(zip(pts, pts[1:])):
        assert distance(pts, z(i)) == delta(i, i % 4)
        mid = tuple((x+y)/2 for x, y in zip(a, b))
        assert distance(pts, mid) == 0 and distance(pts, plus(a, F(1, 10))) == 0
        count += 3
    return count


def prepayment():
    beta = F(7, 8)
    count = 0
    for a in range(11):
        best = max(F((m+1)**a, 2**m) for m in range(2*a+4))
        for m in range(3, 81):
            duration = (m+1)**a
            bound = 8*best
            d = F(8, 2**m)
            assert d*duration <= bound
            paid = -((-bound)//(1-beta))
            assert paid*(1-beta) >= d*duration
            if m+1 > 2*a+1:
                assert (m+2)**a < 2*(m+1)**a
            count += 1
    return count


def checks():
    return {"separation_comparisons": sites(), "polygon_distances": segments(),
            "duration_and_deficit_bounds": prepayment()}
