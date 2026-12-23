"""Exact circulation and finite subpath checks. No optimization libraries."""
from fractions import Fraction as F
from itertools import combinations, product


def solve(rows):
    # A square subsystem returned as a rational vertex or None.
    n = len(rows)
    m = [list(map(F, a))+[F(b)] for a, b in rows]
    for i in range(n):
        pivot = next((k for k in range(i, n) if m[k][i]), None)
        if pivot is None:
            return None
        m[i], m[pivot] = m[pivot], m[i]
        m[i] = [v/m[i][i] for v in m[i]]
        for j in range(n):
            if j != i:
                m[j] = [a - m[j][i]*b for a, b in zip(m[j], m[i])]
    return tuple(r[-1] for r in m)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def polytope(edges, budget):
    n = len(edges)
    equal = [([1]*n, 1)]
    vertices = sorted({a for u, v, _ in edges for a in [u, v]})
    for s in vertices:
        equal.append(([int(u == s)-int(v == s) for u, v, _ in edges], 0))
    leq = [([cost[i] for _, _, cost in edges], r) for i, r in enumerate(budget)]
    leq += [([-int(i == j) for i in range(n)], 0) for j in range(n)]
    result = set()
    for rows in combinations(equal+leq, n):
        v = solve(rows)
        if v and all(dot(a, v) == b for a, b in equal) and all(
                dot(a, v) <= b for a, b in leq):
            result.add(v)
    return sorted(result)


def connected(edges, f):
    arcs = [(u, v) for (u, v, _), x in zip(edges, f) if x]
    nodes = {a for arc in arcs for a in arc}
    for origin in nodes:
        reached = {origin}
        for _ in nodes:
            reached.update(v for u, v in arcs if u in reached)
        if reached != nodes:
            return False
    return bool(nodes)


def support(edges, budget):
    vertices = polytope(edges, budget)
    # Positive support of any convex combination is the union of the
    # participating vertex supports. Enumerate ALL such supports in this test.
    return {tuple(i for i in range(len(edges)) if avg[i])
            for k in range(1, len(vertices)+1)
            for vs in combinations(vertices, k)
            for avg in [tuple(sum(i)/k for i in zip(*vs))]
            if connected(edges, avg)}


def bridge():
    # Connecting arcs are strictly too expensive at the middle of the face.
    edges = [(0, 0, (1, 0)), (1, 1, (0, 1)), (0, 1, (1, 1)), (1, 0, (1, 1))]
    half = F(1, 2)
    assert support(edges, (1, 0)) == {(0,)}
    assert support(edges, (0, 1)) == {(1,)}
    assert not support(edges, (half, half))
    assert polytope(edges, (half, half)) == [(half, half, 0, 0)]
    # Explicit strict-complementarity certificate for maximize 0.
    rows = [[1]*4, [-1]*4, [0, 0, 1, -1], [0, 0, -1, 1],
            [1, 0, 1, 1], [0, 1, 1, 1]]+[
                [-int(i == j) for i in range(4)] for j in range(4)]
    rhs = [1, -1, 0, 0, half, half, 0, 0, 0, 0]
    f = [half, half, 0, 0]
    y = [1, 2, 1, 1, 1, 1, 0, 0, 1, 1]
    assert all(dot(column, y) == 0 for column in zip(*rows))
    assert dot(rhs, y) == 0
    assert all(b >= dot(row, f) and m >= 0 and b-dot(row, f)+m > 0
               for row, b, m in zip(rows, rhs, y))
    for n in range(1, 11):
        r = F(n+1, 2*n)
        assert (0, 1, 2, 3) in support(edges, (r, r))
        period = [0]*(n-1)+[2]+[1]*(n-1)+[3]
        assert all(edges[a][1] == edges[b][0] for a, b
                   in zip(period, period[1:]+period[:1]))
        for k in range(2):
            assert sum(edges[a][2][k] for a in period) == 2*n*r
    return 13


def rotors():
    # A nontrivial normalized circulation, with a choice at every vertex.
    edges = [(0, 0), (0, 1), (1, 1), (1, 0), (1, 2), (2, 1), (2, 2)]
    flow = [3, 2, 5, 2, 7, 7, 11]
    counts = [0]*len(flow)
    v = 0
    prefix = [counts[:]]
    for _ in range(500):
        menu = [i for i, e in enumerate(edges) if e[0] == v]
        k = sum(counts[i] for i in menu)
        mass = sum(flow[i] for i in menu)
        j = next(i for i in menu if counts[i]*mass < (k+1)*flow[i])
        counts[j] += 1
        for i in menu:
            delta = counts[i]*mass-(k+1)*flow[i]
            assert -(len(menu)-1)*mass <= delta <= mass
        v = edges[j][1]
        prefix.append(counts[:])
    checked = largest = 0
    total = sum(flow)
    for i, (a, b) in enumerate(edges):
        menu = [j for j, e in enumerate(edges) if e[0] == a]
        mass = sum(flow[j] for j in menu)
        for start in range(0, 500, 7):
            seen = sum(prefix[start][j] for j in menu)
            for end in range(start+1, 501, 5):
                actual = prefix[end][i]-prefix[start][i]
                departed = sum(prefix[end][j] for j in menu)-seen
                assert abs(mass*actual - flow[i]*departed) <= len(menu)*mass
                largest = max(largest, abs(total*actual-flow[i]*(end-start)))
                checked += 1
    return [checked, str(F(largest, total))]


def potentials():
    # Compare the maximum over every subwalk with the potential recurrence
    # on all 3-vertex graphs with weights in {-1,0,1} on four fixed arcs.
    count = 0
    arcs = [(0, 1), (1, 2), (2, 0), (1, 0)]
    for weights in product([-1, 0, 1], repeat=4):
        finite = sum(weights[:3]) <= 0 and weights[0]+weights[3] <= 0
        values = [0]*3
        for _ in range(2):
            old = values[:]
            for (u, v), w in zip(arcs, weights):
                values[v] = max(values[v], old[u]+w)
        ok = all(values[v] >= values[u]+w for (u, v), w in zip(arcs, weights))
        assert ok == finite
        if ok:
            walks = [(v, 0) for v in range(3)]
            best = 0
            for _ in range(11):
                walks = [(b, z+w) for v, z in walks for (a, b), w in zip(arcs, weights)
                         if v == a]
                best = max(best, max(z for _, z in walks))
            assert best == max(values)
        count += 1
    return count


def starts():
    # The same zero-cost loop at 1 is feasible from 0 only if the
    # transient arc exists, although that arc itself has zero flow.
    count = 0
    for bridge_present, start in product([False, True], [0, 1]):
        edges = [(0, 0, (1,)), (1, 1, (0,))]
        if bridge_present:
            edges.append((0, 1, (1,)))
        assert support(edges, (0,)) == {(1,)}
        reached = {start}
        for _ in range(2):
            reached |= {v for u, v, _ in edges if u in reached}
        restricted = [edge for edge in edges if edge[0] in reached]
        feasible = bool(support(restricted, (0,)))
        assert feasible == (start == 1 or bridge_present)
        count += 1
    return count


def checks():
    intervals, worst = rotors()
    return {"circulation_budgets": bridge(), "start_cases": starts(), "rotor_edge_intervals": intervals,
            "largest_observed_rotor_error": worst, "potential_graphs": potentials()}
