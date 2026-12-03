from collections import Counter
from itertools import combinations, product
from symmetrization_experiment import distance, row_sums, symmetric_by_sums

def triangle_case(cross, diagonals):
    a = [[0] * 4 for _ in range(4)]
    for i in range(3):
        a[i][(i + 1) % 3] = 1
        a[i][3] = a[3][i] = cross[i]
    for i in range(4):
        a[i][i] = diagonals[i]
    return a


def residual_value(a, baseline, root, editable):
    """List all ordinary edge-simple trails; allow repeated visits to vertices."""
    n = len(a)
    best = None

    def walk(v, previous, used, cost):
        nonlocal best
        if v in editable and baseline[v][v] != previous:
            best = cost if best is None else min(best, cost)
        for w in range(n):
            edge = tuple(sorted((v, w)))
            b = baseline[v][w]
            if v == w or edge in used or b == previous:
                continue
            delta = 2 - 2 * ((a[v][w] != b) + (a[w][v] != b))
            walk(w, b, used | {edge}, cost + delta)

    walk(root, baseline[root][root], set(), distance(a, baseline))
    return best


def check_triangles():
    solutions = symmetric_by_sums(4)
    residual = Counter()
    total = 0
    for bits in product((0, 1), repeat=7):
        a = triangle_case(bits[:3], bits[3:])
        candidates = solutions[row_sums(a)]
        base = next(b for b in candidates if distance(a, b) == 4 and b[0][0] != a[0][0])
        for mask in range(16):
            editable = {j for j in range(4) if (mask >> j) & 1}
            possible = [distance(a, b) for b in candidates if all(
                i in editable or a[i][i] == b[i][i] for i in range(4))]
            observed = min(possible, default=None)
            if editable.intersection({0, 1, 2}):
                assert observed == 4
            else:
                assert residual_value(a, base, 0, editable) == observed
                if editable:
                    residual[observed] += 1
            total += 1
    print(f"Triangle and extra vertex: {total} restricted instances.")
    print("Only the exterior diagonal editable, optimal distance:", dict(residual))


def check_matching():
    # Two directed triangles, loopless and otherwise zero: a feasible symmetric
    # output must be a perfect matching. List all such matchings independently.
    def matchings(vertices):
        if not vertices:
            yield []
            return
        x, *others = vertices
        for y in others:
            for rest in matchings([v for v in others if v != y]):
                yield [(x, y), *rest]

    a = [[0] * 6 for _ in range(6)]
    for t in (0, 3):
        for j in range(3):
            a[t + j][t + (j + 1) % 3] = 1
    costs = Counter()
    for matching in matchings(list(range(6))):
        b = [[0]*6 for _ in range(6)]
        for x, y in matching:
            b[x][y] = b[y][x] = 1
        costs[distance(a, b)] += 1
    assert costs == {8: 9, 12: 6}
    print("Two triangles, all diagonals frozen, distance histogram:", dict(costs))


def linear_penalty_input(n):
    # Number u, its two triangle partners, z, x_0,...,x_m in that order.
    a = [[0]*n for _ in range(n)]
    for i in range(3):
        a[i][(i+1) % 3] = 1
    types = [0,0,0,0] + [i % 2 for i in range(n-4)]
    for j in range(3,n):
        for i in range(j):
            if i < 3:
                bit = types[j]
            elif types[i] == types[j]:
                bit = 1 if (i,j) == (3,4) else types[j]
            else:
                forward = i >= 4 and j == i+1
                bit = types[i] if forward else types[j]
            a[i][j] = a[j][i] = bit
    a[-1][-1] = types[-1]
    return a


def minimum_by_rows(a):
    # Enumerate only completions with the target row sums. Diagonals except
    # the last are frozen. This oracle does not use the alternating trail.
    n = len(a)
    target = row_sums(a)
    best = None

    def extend(i, used, cost):
        nonlocal best
        if i == n:
            best = cost if best is None else min(best, cost)
            return
        diag_options = (0,1) if i == n-1 else (a[i][i],)
        for diag in diag_options:
            need = target[i] - used[i] - diag
            if not 0 <= need <= n-i-1:
                continue
            for chosen in combinations(range(i+1,n), need):
                new = used.copy()
                edits = cost + (diag != a[i][i])
                for j in range(i+1,n):
                    bit = int(j in chosen)
                    new[j] += bit
                    edits += (bit != a[i][j]) + (bit != a[j][i])
                if any(new[j] > target[j] or new[j]+n-i-1 < target[j]
                       for j in range(i+1,n)):
                    continue
                extend(i+1,new,edits)

    extend(0,[0]*n,0)
    return best


def check_linear_family():
    distances = []
    for n in range(5,9):
        a = linear_penalty_input(n)
        optimum = minimum_by_rows(a)
        assert optimum == 2*n-2, (n,optimum)
        distances.append(optimum)
    print("One triangle, growing penalty, row-sum oracle n=5..8:", distances)


if __name__ == "__main__":
    check_triangles()
    check_matching()
    check_linear_family()
