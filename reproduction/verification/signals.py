"""Finite checks for observations, delays, restarts and both kinds of sharing."""
from fractions import Fraction as F
from itertools import product


def mesh():
    # Interval (lower, upper, lower closed, upper closed).
    # F(x,u) = x/2 - u. Measurement u=+1 exactly when x>=0.
    # Compare actual cells to exact reachable intervals with the same readings.
    def valid(a):
        lo, hi, lc, hc = a
        return lo < hi or (lo == hi and lc and hc)

    def step(a, u, r):
        lo, hi, lc, hc = a
        if u == 1 and lo < 0:
            lo, lc = F(0), True
        if u == -1 and hi >= 0:
            hi, hc = F(0), False
        if valid((lo, hi, lc, hc)):
            return lo / 2 - u - r, hi / 2 - u + r, lc, hc

    def contains(a, x):
        lo, hi, lc, hc = a
        return (lo < x or (lo == x and lc)) and (x < hi or (x == hi and hc))

    def hits(a, cell):
        lo, hi, lc, hc = a
        x, y, _, _ = cell
        return (x < hi or (x == hi and hc)) and (y > lo or (y == lo and lc))

    cells = [(F(j, 4), F(j+1, 4), True, True) for j in range(-36, 36)]
    initial = (F(-9), F(9), True, True)
    work = {(): ({initial}, initial)}
    count = 0
    for _ in range(7):
        new = {}
        for history, (possible, exact) in work.items():
            for u in [-1, 1]:
                enlarged = step(exact, u, F(3, 2))
                successors = set()
                for old in possible:
                    image = step(old, u, F(5, 4))
                    if image:
                        successors.update(c for c in cells if hits(image, c))
                for c in successors:
                    assert enlarged and all(contains(enlarged, x) for x in c[:2])
                    assert -8 <= c[0] <= c[1] <= 8
                    count += 1
                if successors:
                    new[history + (u,)] = successors, enlarged
        work = new
    assert len(work) == 128
    return count


def errors():
    r, eta, err = F(3, 2), 1, F(1, 10)
    assert 20*4 + F(16, 64) + r + eta < 90
    assert 20*err + F(16, 64) + r + eta < 8
    assert 20 - F(1, 64) - r - eta > 8
    assert 6 + r + eta < 12 and r + eta < 6 and r + eta < 4
    assert 2*12 < 100
    assert F(1, 50) + r/100 + F(1, 100) < F(1, 4)
    assert 1 - F(1, 50) - r/100 - F(1, 100) > F(3, 4)
    checks = 0
    for length in range(2, 65):
        m = 4*length
        gain = 100*(m+1)
        assert F(3, 5)*gain + F(1, 4) + r + eta < F(3, 4)*gain
        assert F(2, 5)*gain - F(1, 4) - m*r - eta > gain/4
        assert F(1, 4)+r+eta < 10
        for spacing in [length, 2*length]:
            for j in range(1, length):
                for previous in [0, 1]:
                    delay = length-j+previous*spacing
                    assert 1 <= delay <= m
                    assert r+eta < 10  # width increase at each shift
                    checks += 1
    return checks


def markers():
    # State for a pair of leaves. Counts, first, last, relative displacement
    # with values outside {-1,0,1} all coded 9.
    def move(state, bits, first_tick):
        cnt, origin, last, diff = state
        born = [b and c == 0 for b, c in zip(bits, cnt)]
        if all(born):
            diff = 0
        elif born[0] and cnt[1]:
            diff = 1 if last[1] else 9
        elif born[1] and cnt[0]:
            diff = -1 if last[0] else 9
        return ([min(2, b+c) for b, c in zip(bits, cnt)],
                list(bits) if first_tick else origin, born, diff)

    tests = 0
    for n in range(1, 8):
        for pair in product(list(product([0, 1], repeat=n)), repeat=2):
            state = ([0]*2, [False]*2, [False]*2, 9)
            for t, bits in enumerate(zip(*pair)):
                state = move(state, bits, t == 0)
            cnt, origin, last, diff = state
            assert cnt == [min(sum(x), 2) for x in pair]
            for j, x in enumerate(pair):
                if sum(x) == 1:
                    i = x.index(1)
                    assert (origin[j], last[j]) == (i == 0, i == n-1)
                    if i < n-1:
                        assert sum(x[:-1]) == 1 and x[:-1].index(1) == i
            if cnt == [1, 1]:
                d = pair[0].index(1)-pair[1].index(1)
                assert diff == (d if abs(d) <= 1 else 9)
            tests += 1
    return tests


def anchors():
    # Enumerate two local encoders on {-1, wildcard, +1} and joint
    # decoder tables for the first output. Swap sources for the second.
    valid = 0
    for f, g in product(list(product([0, 1], repeat=3)), repeat=2):
        if g[0] == g[2]:
            continue  # second bit could not be reported
        for table in product([0, 1], repeat=4):
            def bit(a, b):
                return table[2*f[a]+g[b]]
            if not all(bit(a, b) == a//2 for a in [0, 2] for b in range(3)):
                continue
            assert f[0] != f[2]
            assert len({bit(1, b) for b in range(3)}) == 1
            assert all(bit(a, b) == int(f[a] == f[2])
                       for a, b in product(range(3), repeat=2))
            valid += 1
    assert valid == 16
    return valid


def branching():
    # A common encoder may use both new inputs. Each receiver reports
    # (new bit, reset flag). If reset, both signs must always be decoded.
    counts = {}
    pairs = list(product([0, 1], repeat=2))
    for active in [(1, 1), (1, 0), (0, 1)]:
        valid = 0
        maps = [list(product(range(2**b), repeat=4)) for b in active]
        outputs = [list(product(pairs, repeat=2**b)) for b in active]
        for f, g in product(*maps):
            for d, e in product(*outputs):
                common = []
                for i, signs in enumerate(pairs):
                    (b, z), (c, q) = d[f[i]], e[g[i]]
                    if z != q or ((z or active[0]) and b != signs[0]):
                        break
                    if (z or active[1]) and c != signs[1]:
                        break
                    common.append(z)
                else:
                    assert len(set(common)) == 1
                    assert f[0] == f[1] and f[2] == f[3]
                    assert g[0] == g[2] and g[1] == g[3]
                    if not all(active):
                        assert common[0] == 0
                    valid += 1
        counts["".join(map(str, active))] = valid
    assert counts == {"11": 8, "10": 4, "01": 4}
    return counts


def checks():
    return {"successor_cells_with_histories": mesh(), "probe_indices": errors(),
            "marker_pairs": markers(), "valid_anchor_tables": anchors(),
            "valid_reset_and_bit_tables": branching()}
