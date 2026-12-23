"""Critical periods and burst guards, with integer powers and certified log bounds."""
from fractions import Fraction as F
from itertools import product
from math import prod
from timing import period


def critical(peak, p, q, length):
    # B=p/q < log_2(peak/(peak-1)). Compare critical-window ratios
    # (log_2 a-B)/n by positive integer powers, avoiding logs altogether.
    assert 2**p * (peak-1)**q < peak**q
    count = two = 0
    for n in range(1, length+1):
        for word in product(range(1, peak+1), repeat=n):
            high, old_len = None, None
            for i in range(n):
                a = 1
                for j in range(i, n):
                    a *= word[j]
                    l = j+1-i
                    if a**q <= 2**p:
                        continue
                    if high is None or (a**(q*old_len) << (p*l)) > (
                            high**(q*l) << (p*old_len)):
                        high, old_len, start = a, l, i
            count += 1
            if high is None:
                assert all(x**q <= 2**p for x in word)
                continue
            segment = word[start:start+old_len]
            assert prod(segment) == high and len(set(segment)) <= 2
            two += int(len(set(segment)) == 2)
            for i in range(1, old_len+1):
                numer = prod(segment[:i])**(old_len*q) << (p*i)
                denom = high**(i*q)
                assert denom <= numer <= (denom << (p*old_len))
                if len(set(segment)) == 2:
                    # exponent identity for prefix residue modulo log_2(H/L)
                    big, small = max(segment), min(segment)
                    t = segment[:i].count(small)
                    assert prod(segment[:i])*big**t == big**i * small**t
    return count, two


def guards(b):
    params = []
    for k in (1, 2):
        lo = max(F(k, k+1), 1-b/k)
        hi = 1-b/(k+1)
        r = (lo+hi)/2
        assert lo < r < hi
        params.append(r)
    count = 0
    for n in range(1, 11):
        for bits in product([0, 1], repeat=n):
            for k, r in enumerate(params, 1):
                d, m = r.denominator, r.numerator
                legal = all(sum(bits[i:j])*d*b.denominator <=
                            (j-i)*m*b.denominator + b.numerator*d
                            for i in range(n) for j in range(i+1, n+1))
                assert legal == ("1"*(k+1) not in "".join(map(str, bits)))
                count += 1
    # Explore the entire finite guard graph. State = trailing highs
    # and next nonreset phase. A second reset can only enter a dead end.
    first = (1, 1, 1)
    queue, seen, reset_targets = [first], set(), set()
    while queue:
        a, c, phase = queue.pop()
        if (a, c, phase) in seen:
            continue
        seen.add((a, c, phase))
        for z in [0, 1]:
            next_state = (a+1 if z or phase == 0 else 0,
                          c+1 if z or phase == 1 else 0, 1 if z else 1-phase)
            if next_state[0] <= 1 and next_state[1] <= 2:
                queue.append(next_state)
                if z:
                    reset_targets.add(next_state)
    assert all(s[:2] == (1, 2) for s in reset_targets)
    assert all(not (s[0]+1 <= 1 or s[1]+1 <= 2) for s in reset_targets)
    return count


def log_bounds(k):
    d = 2**20
    p = (k**d).bit_length()-1
    return F(p, d), F(p+1, d)


def pin(peak):
    a, A = log_bounds(peak)
    b, B = log_bounds(peak-1)
    g, G = a-B, A-b
    T = 2*b+F(11, 8)*g
    alpha = g/32
    assert 2*B + F(5, 4)*G < T < 2*b + F(3, 2)*g
    assert 0 < alpha < g/16
    rates = []
    for j in range(7):
        x = a-F(5, 8)*alpha/2**j
        y = T-x
        assert alpha/2**(j+1) < a-x <= A-x < 3*alpha/2**(j+2)
        assert j*(A-x) < alpha
        freqs = []
        for z in (x, y):
            assert B < z < a
            den = 2**24
            q = F(((z-B)*den//(A-B))-1, den)
            assert 0 < q < 1
            # Use two affine enclosures of the mean instead of floating logs.
            assert z-alpha/2**(j+5) < b*(1-q)+a*q <= B*(1-q)+A*q < z
            freqs.append(q)
        rates.append(((x, y), freqs))
    for i, (coordinates, _) in enumerate(rates):
        for j, (_, pair) in enumerate(rates):
            if i == j:
                assert all((1-q)*B+q*A < x for x, q in zip(coordinates, pair))
            else:
                assert any((1-q)*b+q*a > x for x, q in zip(coordinates, pair))
    return len(rates)**2


def threshold():
    # At B=gap, measured in units of one gap, floor words give exact
    # rates even for nonbinary peaks (remove the constant low cost).
    count = 0
    for d in range(2, 26):
        w = period(F(1, d), up=False)
        for i in range(d):
            for length in range(1, 2*d+1):
                cost = sum((3*w)[i:i+length])
                assert d*cost-length <= d
                if i == 0:
                    assert d*cost <= length
                count += 1
        assert sum(w) == 1
    return count


def checks():
    results = [critical(*case) for case in [(2, 1, 2, 9), (3, 1, 2, 6),
                                            (4, 1, 4, 5), (8, 1, 8, 4)]]
    return {"words_below_gap": sum(x for x, _ in results),
            "two_letter_maximizers": sum(y for _, y in results),
            "guard_word_comparisons": sum(guards(x) for x in [F(1, 8), F(1, 2), F(7, 8)]),
            "index_pairs_at_peaks_2_3_4_8": sum(pin(p) for p in [2, 3, 4, 8]),
            "intervals_at_exact_gap": threshold()}
