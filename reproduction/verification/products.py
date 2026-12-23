"""An exact, finite certificate-language instance of the signed-product lemma."""
from fractions import Fraction as F
from itertools import product

# I^j J prints a^j# on T. A transition D^k E | prints a^k# on T
# and a^(k+1)# on U. The only halting configuration is the empty tape.
# ! prints its separator on U. Configurations here are a toy unary eraser.
OUT = {"I": ("a", ""), "J": ("#", ""), "D": ("a", "a"),
       "E": ("", "a"), "|": ("#", "#"), "!": ("", "#")}
LETTERS = tuple(OUT)
STEP = {(0, "I"): 0, (0, "J"): 1, (1, "D"): 2, (2, "D"): 2,
        (1, "E"): 3, (2, "E"): 3, (3, "|"): 1, (1, "!"): 4}
K = 3
DIM = 12


def encode(word):
    value = 0
    for symbol in word:
        value = 3*value + (1 if symbol == "a" else 2)
    return value


def transition(letter):
    t, u = OUT[letter]
    a, b = 3**len(t), encode(t)
    c, d = 3**len(u), encode(u)
    # 1, x, y, x^2, xy, y^2 and the six automaton indicators
    jac = [[1, 0, 0, 0, 0, 0], [b, a, 0, 0, 0, 0], [d, 0, c, 0, 0, 0],
           [b*b, 2*a*b, 0, a*a, 0, 0], [b*d, a*d, b*c, 0, a*c, 0],
           [d*d, 0, 2*c*d, 0, 0, c*c]]
    rows = [row + [0]*6 for row in jac] + [[0]*DIM for _ in range(6)]
    for s in range(6):
        rows[6+STEP.get((s, letter), 5)][6+s] = 1
    return rows


def split(row):
    return [max(0, v) for v in row] + [max(0, -v) for v in row]


def double(mat):
    return [split(row) for row in mat] + [split([-x for x in row]) for row in mat]


MATRICES = {z: double(transition(z)) for z in LETTERS}
# Keep the common positive denominator outside integer products.
SCALE = 4*4**K * max(sum(row) for mat in MATRICES.values() for row in mat)
V = [1]+[0]*5+[1]+[0]*5
V += [-x for x in V]
H = split([-1, 0, 0, -2, 4, -2] + [0]*4 + [2, 0])
HNEG = H[DIM:]+H[:DIM]
DEN = sum(H)


def dot(row, vec):
    return sum(a*x for a, x in zip(row, vec) if a)


SPARSE = {z: [[(i, a) for i, a in enumerate(row) if a] for row in mat]
          for z, mat in MATRICES.items()}


def update(letter, vec):
    return [sum(a*vec[i] for i, a in row) for row in SPARSE[letter]]


def word_product(word):
    v = V[:]
    for z in word:
        v = update(z, v)
    return v


def enumeration():
    import re
    regular = re.compile(r"I*J(?:D*E\|)*!")
    scores = 0
    positives = []
    for j in range(3):
        pref = "I"*j+"J"
        def visit(suffix, vec, limit):
            nonlocal scores
            word = pref+suffix
            t, u = ["".join(OUT[z][k] for z in word) for k in [0, 1]]
            integer = 2*bool(regular.fullmatch(word))-1-2*(encode(t)-encode(u))**2
            assert vec[DIM:] == [-x for x in vec[:DIM]]
            assert dot(H, vec) == integer == -dot(HNEG, vec) and integer != 0
            if integer > 0:
                positives.append(word)
            scores += 1
            if limit:
                for z in LETTERS:
                    visit(suffix+z, update(z, vec), limit-1)
        visit("", word_product(pref), 5)
    assert positives == ["J!", "IJE|!"]
    correct = ["I"*j+"J"+"".join("D"*k+"E|" for k in reversed(range(j)))+"!"
               for j in range(9)]
    for word in correct:
        vec = word_product(word)
        assert dot(H, vec) == 1 and dot(HNEG, vec) == -1
        assert F(1, DEN*SCALE**len(word)) > 0
    return scores, len(correct)


def weights(a):
    result = {z: F(0) for z in LETTERS}
    norm = F(0)
    for i, sigma in enumerate(product([-1, 1], repeat=K)):
        w = F(1)
        for y, s in zip(a, sigma):
            w *= F(1+s*y, 2)
        result[LETTERS[i % len(LETTERS)]] += w
        norm += abs(w)
    assert sum(result.values()) == 1 and norm <= 4**K
    return result


def mixed_step(vec, a, noise):
    c = weights(a)
    terms = [(w, update(z, vec)) for z, w in c.items()]
    return [sum(w*v[i] for w, v in terms)/SCALE + noise[i]-1
            for i in range(len(vec))]


def mixtures():
    rowsum = max(sum(row) for mat in MATRICES.values() for row in mat)
    assert F(4**K * rowsum, SCALE) <= F(1, 4)
    assert min(a for mat in MATRICES.values() for row in mat for a in row) >= 0
    assert min(H+HNEG) >= 0 and max(map(abs, V)) <= 1
    assert sum(H) == sum(HNEG) == DEN
    corner = list(product([-1, 1], repeat=K))
    assert {z for a in corner for z, w in weights(a).items() if w == 1} == set(LETTERS)
    for a in product([-4, 0, 4], repeat=K):
        assert sum(abs(w) for w in weights(a).values()) * rowsum <= F(SCALE, 4)
    inputs = corner + [(F(1, 3), F(-1, 2), F(1, 5)), (0, 0, 0)]
    count = 0
    ones = [1]*(2*DIM)
    lowered = [F(i%5, 2)-1 for i in range(2*DIM)]
    init = [F(x, SCALE) for x in word_product("J")]
    for a, b in product(inputs, repeat=2):
        high = mixed_step(init, a, ones)
        low = mixed_step(init, a, lowered)
        for u, v in [(high, low), (mixed_step(high, b, ones), mixed_step(low, b, lowered))]:
            assert all(-4 <= y <= x <= 4 for x, y in zip(u, v))
            assert dot(H, v) <= dot(H, u) and dot(HNEG, v) <= dot(HNEG, u)
        expected = sum(c*d*dot(H, word_product("J"+z+t))
                       for z, c in weights(a).items() for t, d in weights(b).items() if c*d)
        assert dot(H, mixed_step(high, b, ones)) == F(expected, SCALE**3)
        count += 1
    return count


def checks():
    count, valid = enumeration()
    return {"products_compared": count, "explicit_accepting_words": valid,
            "mixed_input_pairs": mixtures(), "matrix_divisor": SCALE,
            "matrix_row_bound_outside_unit_cube": "1/4"}
