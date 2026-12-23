"""Quadratic selectors, sharp disturbance endpoints and translated storage."""
from fractions import Fraction as F
from itertools import product
from products import (DEN, DIM, H, LETTERS, MATRICES, dot, update, word_product)


def gates():
    checks = 0
    for length in range(2, 65):
        m = 4*length
        g = 100*(m+1)**3
        assert F(16, 100)*g-m*(F(3, 2)*m+1) > F(1, 10)*g
        assert 16*g + F(3, 2)+1 < 16*g+10
        for p in range(3, 16):
            assert F(1, 10*p)+F(5, 200*p) < F(1, 4*p)
            assert F(1, p) > F(1, 4*p)
            checks += 1
    # Arbitrary preceding labels at a reset: a current mismatch must
    # deactivate every clause that inspects the old record.
    for n in range(1, 16):
        M, slack = 100, F(1, 50)
        h = 10*M*n//slack+1
        assert 10*M*n < h*slack
        assert M*(1-F(3+9*(n-1), h)) > M-1
        assert -M*F(5*n, h) > -slack
    return checks


def selector():
    # Two tests on one hidden variable x: x-1<=0, -x-1<=0.
    eps, gamma = F(1, 1024), F(1, 4)
    D, W = 1024, 16384
    q, b = 1, 2
    assert 4*D*eps > 2
    base = 4*(q*W+b*D)

    def quadratic(a, theta, x):
        return (W*a*a+D*sum(t*t for t in theta)+eps*x*x
                +(2+theta[0])*(x-1)+(2+theta[1])*(-x-1))
    # After minimizing over theta the coefficient of x^2 is positive
    # and the minimum is -4-1/(2D).
    assert eps > F(1, 2*D) and W > 4*b*D+2*gamma+4+F(1, 2*D)
    assert quadratic(1, (0, 0), 0) < base
    delta = F(1, 2**21)
    assert (4*delta+delta**2)*(q*W+b*D)+2*b*delta+eps < gamma
    checked = 0
    for i in range(-32, 33):
        x = F(i, 32)
        for corners in product([-1, 1], repeat=3):
            a, t, u = [s*(2+delta) for s in corners]
            assert quadratic(a, (t, u), x) <= base+gamma
            checked += 1
    for s in [-1, 1]:
        value = quadratic(2, (2*s, -2*s), s*(1+gamma))
        assert value >= base+4*gamma > base+gamma
    return checked


def labels():
    n = 0
    H0 = 1000000
    for size in range(1, 7):
        for i in range(size):
            for r in [2, 3]:
                best = (H0+r)**2 + (size-1)*r**2
                values = [sum((x+(H0 if l == i else 0))**2
                              for l, x in enumerate(v))
                          for v in product([-r, r], repeat=size)]
                assert max(values) == best
                n += len(values)
    return n


def psi(z):
    return ((16+z)*F(1, 17))**2


def products():
    # Compare every summarized sign, including a subsequent test update.
    # A fresh mixture dimension of three represents the six toy letters.
    maximum = max(sum(row) for mat in MATRICES.values() for row in mat)
    radius = 4*(5+1)
    unit = max(4*radius**3*maximum, maximum**2)
    lam = F(1, unit)
    assert lam*maximum**2 <= 1 and radius**3*lam*maximum <= F(1, 4)
    c0, gamma = F(1, DEN), F(1, 4)
    eps = gamma*c0/(34*(2*DIM))
    assert eps*(2*DIM) < gamma*c0/17 and psi(F(-3, 2)) < F(3, 4)
    assert psi(1) == 1 and psi(F(100001, 100000)) > 1
    count = accepted = 0
    for suffix_len in range(4):
        for suffix in product(LETTERS, repeat=suffix_len):
            word = "J"+"".join(suffix)
            core = word_product(word)
            for waits in [0, 4, 20]:
                scale = lam**len(word) * F(1, 4)**waits
                score = dot(H, core)*scale*c0
                assert score and abs(score) >= c0*scale
                # Next input chosen at a vertex, or the mean of two vertices.
                first, second = update("I", core), update("!", core)
                for d in [0, F(1, 3), 1]:
                    nums = [(1-d)*v+d*w for v, w in zip(first, second)]
                    assert sum(nums) == 0
                    norm = sum(v*v for v in nums)*(scale*lam)**2
                    assert norm <= 2*DIM*scale
                    # At the upper corner the cross terms 34*y_i cancel.
                    if suffix_len <= 1:
                        assert sum((17+v*scale*lam)**2 for v in nums) == 17**2*2*DIM+norm
                    excess = eps*norm + gamma*(psi(1+score)-1)
                    assert (excess > 0) == (score > 0) and excess != 0
                    if score < 0:
                        assert 1-psi(1+score) >= -score/17
                    accepted += int(score > 0)
                    count += 1
    assert accepted > 0
    return count, accepted


def extra_inputs():
    tested = 0
    for delta in [F(0), F(1, 100)]:
        for raw in [-(1+delta), -1, 0, 1, 1+delta]:
            alpha = F(1+raw, 2)
            for score in [F(-1, 50), F(0), F(1, 50), F(51, 50)]:
                update_value = alpha*score-2*(1-alpha)
                assert -3 < update_value-F(3, 100) <= update_value+F(3, 100) < 2
                if score <= F(1, 50):
                    assert update_value+F(3, 100) < F(1, 4)
                if raw == -1:
                    assert update_value == -2
                if delta == 0:
                    assert abs(update_value) <= 2
                tested += 1
    # Worst upper end on a unary choice. The smallest possible value
    # on a nominal finite run stays at least -5.
    z = F(-3)
    lower = F(-5)
    for _ in range(200):
        z = z/2
        lower = lower/2-2
        assert -5 <= lower <= z < 0 and psi(z+1) < 1
    for k in range(1, 51):
        delta = F(1, 2**k)
        z = -3+delta
        for _ in range(k+2):
            z = z/2+delta
        assert z > 0 and psi(z+1) > 1
    return tested


def radius_check():
    # A two-test instance of (12.9) at the ordinary maximum. With all
    # selectors at -2 the affine terms vanish. Increase only w_z.
    eps, gamma = F(1, 1024), F(1, 4)
    weight, penalty = 16384, 1024
    base = 4*(weight+2*penalty)
    ordinary = 4
    dimension = 2
    limit = base+gamma+eps*(ordinary+17**2*dimension)
    count = 0
    for sign in [-1, 1]:
        a = sign+sign
        theta = [-1-1, -1-1]
        affine = sum((2+t)*g for t, g in zip(theta, [-1, -2]))
        assert affine == 0
        next_y = [16+1-1+1 for _ in range(dimension)]
        value = (weight*a*a + penalty*sum(t*t for t in theta) + affine
                 + eps*(ordinary+sum(t*t for t in next_y)))
        for delta in [F(0)] + [F(1, 2**k) for k in range(1, 11)]:
            z = (1+delta)-1+1
            total = value+gamma*psi(z)
            assert (total == limit) if delta == 0 else (total > limit)
            count += 1
    return count


def checks():
    comparisons, positive = products()
    return {"inequality_and_delay_bounds": gates(), "selector_vertices": selector(),
            "translated_norm_checks": comparisons, "positive_score_checks": positive,
            "radius_check_endpoints": radius_check(),
            "one_hot_corners": labels(), "indicator_endpoints": extra_inputs()}
