"""Tests for the tree construction, shifted factors and four-tick frame count."""
from itertools import product
from functools import lru_cache


def level(t):
    i = 0
    while t % 5 == 4:
        t //= 5
        i += 1
    return i, t % 5, t//5


def sign(t, params, phase):
    i, digit, group = level(t)
    if digit >= 2:
        return 5-2*digit
    return 1 if ((group+phase[i])//params[i]) % 2 == 0 else -1


def fits(word, offset, node):
    # Try the specified offset. Shared original phase is NOT provided.
    n = len(word)
    slots = [{} for _ in range(n)]
    for k, observed in enumerate(word):
        i, digit, group = level(k+offset)
        if i >= n:
            continue
        if digit >= 2:
            if observed != 5-2*digit:
                return False
            continue
        if slots[i].setdefault(group, observed) != observed:
            return False
    for j, data in enumerate(slots):
        m = node[j]
        if m > n:
            vals = list(data.values())
            if sum(a != b for a, b in zip(vals, vals[1:])) > 1:
                return False
        elif not any(all((1 if (t+p)//m % 2 == 0 else -1) == v
                         for t, v in data.items()) for p in range(2*m)):
            return False
    return True


def factor_tests():
    # Every offset tested is the starting integer modulo 5^n. For small
    # lengths independently exhaust offsets and compare passing patterns.
    count = patterns = 0
    for m in [(1, 2, 3), (3, 1, 2), (1, 1, 1), (11, 2, 1)]:
        params = m+(2,)*12
        phase = (1, 2, 3)+(0,)*12
        for origin in [0, 24, 123, 3124, 5**8-4]:
            word = [sign(t, params, phase) for t in range(origin, origin+100)]
            for n in range(1, 13):
                for k in range(101-n):
                    assert fits(word[k:k+n], (origin+k) % 5**n, params)
                    count += 1
        for n in range(1, 5):
            allowed = {w for w in product([-1, 1], repeat=n)
                       if any(fits(w, h, params) for h in range(5**n))}
            assert 0 < len(allowed) <= 2**n
            # Compare the language independently using all phases. In this
            # small range the offset carrying a position beyond n levels
            # leaves at most one free bit.
            actual = set()
            for h in range(5**n):
                by_level = {}
                for k in range(n):
                    i, d, g = level(h+k)
                    by_level.setdefault(i, []).append((k, d, g))
                possibilities = set([()])
                for i, positions in by_level.items():
                    if i >= n:
                        choices = [((positions[0][0], s),) for s in [-1, 1]]
                    else:
                        l = params[i]
                        choices = {tuple((k, 5-2*d if d >= 2 else
                                         (-1)**((g+p)//l)) for k, d, g in positions)
                                   for p in range(2*l)}
                    possibilities = {seq+addition for seq in possibilities for addition in choices}
                actual.update(tuple(s for k, s in sorted(x)) for x in possibilities)
            assert actual == allowed
            patterns += len(allowed)
    return count, patterns


def discrepancy():
    count = forced = 0
    params = (2, 3, 1, 4, 2, 8)
    phase = (1, 4, 7, 3, 0, 5)
    pref = [0]
    for t in range(5000):
        pref.append(pref[-1] + sign(t, params, phase))
    for h in range(5):
        cap = sum(2*m+8 for m in params[:h])
        for start in range(0, 1000, 13):
            for n in range(1, 4001, 17):
                assert (abs(pref[start+n]-pref[start])-cap-1)*5**h <= n
                count += 1
    # Long constant groups with every unresolved deeper sign hostile.
    for i in range(4):
        b = 5**(i+1)
        for s, a in product([-1, 1], [1, 2, 16, 49]):
            total = 0
            for t in range(a*b):
                j, d, _ = level(t)
                if j > i:
                    total -= s
                elif j == i and d < 2:
                    total += s
                else:
                    total += sign(t, params, phase)
            assert s*total >= a - sum(2*m+8 for m in params[:i])
            forced += 1
    return count, forced


def prefix_cost():
    # Exact minimum of doubled accumulated excess minus the doubled
    # penalties in the reset-count inequality after every reset/extra-use pattern of length 16.
    @lru_cache(maxsize=None)
    def paths(phase, remaining):
        if not remaining:
            return 0, 1
        # reset or legal continuation, exact or one extra transmission
        required = (2, 2, 1, 1)[phase]
        candidates = []
        size = 0
        for paid, delta, next_phase in [(2, 1, 0), (required, 0, (phase+1)%4),
                                         (required+1, 2, (phase+1)%4)]:
            low, count = paths(next_phase, remaining-1)
            candidates.append(2*paid-3-delta+low)
            size += count
        return min(candidates), size
    for n in range(1, 17):
        lower, count = paths(0, n)
        assert lower >= 0 and count == 3**n
    for n in range(1, 10):
        for signs in product([-1, 1], repeat=n):
            x, y = [sum(2+2*int(s == digit) for s in signs) for digit in [1, -1]]
            assert (x, y) == (3*n+sum(signs), 3*n-sum(signs))
    return count


def checks():
    factors, patterns = factor_tests()
    bounds, lower = discrepancy()
    return {"factor_tests": factors, "small_passing_patterns_with_fixed_choices": patterns,
            "discrepancy_bounds": bounds, "hostile_tail_blocks": lower,
            "prefix_charge_histories_by_dynamic_programming": prefix_cost()}
