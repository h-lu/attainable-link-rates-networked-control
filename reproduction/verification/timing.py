"""Mechanical words, charged prefixes, frame interpolation and boundary examples."""
from fractions import Fraction as F
from itertools import product


def ceiling(x):
    return -((-x.numerator)//x.denominator)


def floor(x):
    return x.numerator//x.denominator


def period(p, up=True):
    f = ceiling if up else floor
    return tuple(f((i+1)*p)-f(i*p) for i in range(p.denominator))


def mechanical():
    intervals = 0
    for p in sorted({F(j, n) for n in range(1, 20) for j in range(n+1)}):
        for up in [False, True]:
            word = period(p, up)
            assert set(word) <= {0, 1} and F(sum(word), len(word)) == p
            prefix = [0]
            for bit in 3*word:
                prefix.append(prefix[-1]+bit)
                assert prefix[-1] == (ceiling if up else floor)((len(prefix)-1)*p)
            for i in range(len(word)):
                for l in range(1, 2*len(word)+1):
                    assert abs((prefix[i+l]-prefix[i])*p.denominator-l*p.numerator) < p.denominator
                    intervals += 1
    return intervals


def executions():
    # Word at the origin is repeatedly rotated right-to-left by the
    # local cell rule. Insertions shift their own flagged symbols.
    ps = [F(0), F(1, 3), F(3, 7), F(2, 3), F(1)]
    for p, q, r in product(ps, repeat=3):
        for first in [0, 1, 4]:
            for insert in [1, 2, 5]:
                track = list(period(p))
                emitted = []
                def rotate(track, rate, n):
                    for _ in range(n):
                        command = track[0]
                        emitted.append((command, rate))
                        track[:] = track[1:]+[command]
                rotate(track, p, first)
                buffer = [(bit, i+1 == insert) for i, bit in enumerate(
                          (period(q)*insert)[:insert])]
                saved = list(track)
                while True:
                    bit, flag = buffer[0]
                    emitted.append((bit, q))
                    buffer[:] = buffer[1:]+[(None, False)]
                    if flag:
                        break
                assert track == saved
                rotate(track, p, 8)
                assert [x for x, _ in emitted[:first]+emitted[first+insert:]] == list(
                        (period(p)*(first+8))[:first+8])
                rotate(list(period(r)), r, 6)
                yield emitted


def frames():
    # Every physical prefix, including interruption BEFORE verification,
    # after verification, and in a frame with pro-rated previous charges.
    trials = ticks = 0
    for word in executions():
        trials += 1
        paid = F(0)
        for d, p in word:
            paid += d-p
            assert paid >= 0
        for length in (2, 4, 7):
            carry = F(0)
            delayed = F(0)
            for d, p in word:
                for j in range(1, 2*length+1):
                    prev = min(j, length) + max(0, j-length)*d
                    assert 2*prev >= j*(1+d)
                    charge = F(j)*(1+p)/2 if j >= length else j
                    assert carry+prev-charge >= 0
                    if j <= length:
                        assert delayed+j*(d-p) >= 0
                    ticks += 1
                carry += length*(d-p)
                delayed += length*(d-p)
                assert carry == delayed >= 0
    return trials, ticks


def examples():
    # Constant sums in both parametrizations. A convex scalar price test
    # can always use an endpoint. Both exact endpoint orderings are checked.
    def vector(t):
        return [(1+v)/2 for v in [t, 1-t, 1-t, t]]
    points = [vector(F(1, 2)+F(1, 2**(j+4))) for j in range(32)]
    endpoints = [vector(F(1, 4)), vector(F(3, 4))]
    for p in points + endpoints:
        assert {p[0]+p[1], p[2]+p[3], p[0]+p[2], p[1]+p[3]} == {F(3, 2)}
    for p, q in product(points + endpoints, repeat=2):
        assert p == q or not all(x <= y for x, y in zip(p, q))
    prices = 0
    for lam in product(range(3), repeat=4):
        def price(vec):
            return sum(c*x for c, x in zip(lam, vec))
        cheapest = min(map(price, endpoints))
        for p in points:
            assert price(p) >= cheapest
            prices += 1
    return prices


def offsets():
    # Finite analogue of the arithmetical encoding: a 2x2x2 truth cube.
    # Only l,m,k = 1,2 are quantified in this finite check.
    count = 0
    for bits in product([False, True], repeat=8):
        def data(l, m, k):
            return bits[4*(l-1)+2*(m-1)+k-1]
        def theta(r, s):
            return max([0]+[F(1, 2**(l+5)) for l in range(1, s+1)
                        if all(any(not data(l, m, k) for k in range(1, s+1))
                               for m in range(1, r+1))])
        value = min(max(theta(r, s) for s in [1, 2]) for r in [1, 2])
        test = all(any(all(data(l, m, k) for k in [1, 2]) for m in [1, 2])
                   for l in [1, 2])
        assert (value == 0) == test
        count += 1
    return count


def parameter_codes():
    # A prefix denotes the closed interval of all possible continuations.
    # Interleaving distributes two strings in the universal-relation part.
    universal = F(1, 3), F(3, 8)
    choice = F(7, 16), F(15, 32)
    assert F(1, 4) < universal[0] < universal[1] < choice[0] < choice[1] < F(1, 2)

    def cylinder(word, lo, hi):
        left, right = lo, hi
        value = 0
        for digit in word:
            third = (right-left)/3
            if digit:
                left += 2*third
            else:
                right -= 2*third
            value = 3*value+2*digit
        power = 3**len(word)
        assert left == lo+(hi-lo)*F(value, power)
        assert right == lo+(hi-lo)*F(value+1, power)
        return left, right

    total = 0
    for bounds, arity, levels in [(universal, 2, 5), (choice, 1, 8)]:
        for length in range(1, levels+1):
            words = list(product([0, 1], repeat=length))
            spans = []
            for args in product(words, repeat=arity):
                code = tuple(x for column in zip(*args) for x in column)
                assert all(code[i::arity] == w for i, w in enumerate(args))
                span = cylinder(code, *bounds)
                p, q = cylinder(code[:-arity], *bounds)
                assert p <= span[0] < span[1] <= q
                spans.append(span)
                total += 1
            spans.sort()
            assert all(x[1] < y[0] for x, y in zip(spans, spans[1:]))
    return total


def prefix_choice():
    # At a fixed finite horizon m, choose by successively testing whether
    # an extension occurs at the head of a trial reaching that horizon.
    # Compare against a direct sorted list of qualifying prefixes.
    words = [w for n in range(1, 6) for w in product([0, 1], repeat=n)]
    count = 0
    for trials in product(words, repeat=2):
        for m in range(1, max(map(len, trials))+1):
            prefix = ()
            for step in range(m):
                for bit in [0, 1]:
                    candidate = prefix+(bit,)
                    if any(len(w) >= m and w[:step+1] == candidate for w in trials):
                        prefix = candidate
                        break
                else:
                    raise AssertionError("nonextendible prefix")
            assert prefix == min(w[:m] for w in trials if len(w) >= m)
            count += 1
    return count


def physical_prefixes():
    # Build literal streams, including a reset, without using the prefix
    # formula. Compare every possible cutoff, also at the exact end.
    count = 0
    for size in range(7):
        for word in product([0, 1], repeat=size):
            for length in range(2, 8):
                delayed = [1] * (1+length)
                framed = [1]
                for bit in word:
                    delayed.extend([bit] * length)
                    framed.extend([1] * length + [bit] * length)
                actual = 0
                for ticks, bit in enumerate(delayed, 1):
                    actual += bit
                    startup = min(ticks, 1+length)
                    k, j = divmod(ticks-startup, length)
                    expected = startup + length*sum(word[:k])
                    if j:
                        expected += j*word[k]
                    assert actual == expected
                    count += 1
                actual = 0
                for ticks, bit in enumerate(framed, 1):
                    actual += bit
                    k, j = divmod(ticks-1, 2*length)
                    base = k+sum(word[:k])
                    if j < length:
                        assert actual == 1+length*base+j
                    else:
                        assert actual == 1+length*(base+1)+(j-length)*word[k]
                        extended = k+1+sum(word[:k+1])
                        assert 2*(actual-1) >= (2*length-j)*base+j*extended
                    count += 1
    return count


def prepaid_delays():
    # A scalar proposal below a generator b=s+gap. Charge the D full
    # outputs and the first T proposed outputs to the same point b.
    # The test bound T is supplied here, not inferred by simulation.
    beta = F(7, 8)
    count = 0
    for s, gap, tests, length in product(
            [F(0), F(1, 4), F(1, 3), F(2, 3)], [F(1, 32), F(1, 8)],
            range(1, 9), [2, 4, 7]):
        b = s+gap
        assert b < beta
        prep = ceiling(tests*gap/(1-beta))
        assert length*prep*(1-b) >= length*tests*gap
        bits = [1]*prep + list((period(s)*tests)[:tests])
        for framed in [False, True]:
            # Exclude reset and (in the delayed case) row zero. These
            # ticks pay their own unit assignment and cannot help here.
            cost = ticks = 0
            for bit in bits:
                stream = ([1]*length if framed else []) + [bit]*length
                for j, unit in enumerate(stream, 1):
                    cost += unit
                    ticks += 1
                    if framed and j < length:
                        assert cost-j >= (ticks-j)*(1+b)/2
                    else:
                        assert cost >= ticks*((1+b)/2 if framed else b)
                    count += 1
    return count


def checks():
    samples, ticks = frames()
    return {"mechanical_intervals": mechanical(), "paused_and_replaced_words": samples,
            "partial_frame_comparisons": ticks, "price_comparisons": examples(),
            "finite_quantifier_tables": offsets(),
            "ternary_cylinders": parameter_codes(),
            "finite_prefix_choices": prefix_choice(),
            "physical_prefixes": physical_prefixes(),
            "prepaid_cutoffs": prepaid_delays()}
