"""Bounded verification of the distance formula and diagonal constraints."""

from collections import defaultdict
from itertools import combinations_with_replacement, product
from random import Random


def row_sums(matrix):
    return tuple(map(sum, matrix))


def distance(left, right):
    return sum(x != y for a, b in zip(left, right) for x, y in zip(a, b))


def disagreements(matrix):
    return {(i, j) for i in range(len(matrix)) for j in range(i)
            if matrix[i][j] != matrix[j][i]}


def components(edges):
    pending = set(edges)
    while pending:
        vertices = set(next(iter(pending)))
        group = set()
        while True:
            adjacent = {edge for edge in pending if not vertices.isdisjoint(edge)}
            if not adjacent:
                break
            group.update(adjacent)
            pending.difference_update(adjacent)
            vertices.update(vertex for edge in adjacent for vertex in edge)
        yield vertices, group


def symmetrize(matrix, editable):
    """Keep already symmetric off-diagonal pairs and attain the lower bound."""
    result = [list(row) for row in matrix]
    for vertices, edges in components(disagreements(matrix)):
        odd = len(edges) % 2
        roots = editable & vertices if odd else vertices
        if not roots:
            return None
        root = min(roots)
        adjacency = {i: set() for i in vertices}
        for i, j in edges:
            adjacency[i].add(j)
            adjacency[j].add(i)
        stack, reverse_tour = [root], []
        while stack:
            i = stack[-1]
            if adjacency[i]:
                j = min(adjacency[i])
                adjacency[i].remove(j)
                adjacency[j].remove(i)
                stack.append(j)
            else:
                reverse_tour.append(stack.pop())
        tour = reverse_tour[::-1]
        assert len(tour) == len(edges) + 1 and tour[0] == tour[-1]
        take = matrix[root][root] if odd else 1
        for i, j in zip(tour, tour[1:]):
            result[i][j] = result[j][i] = take
            take = 1 - take
        if odd:
            result[root][root] ^= 1
    return tuple(map(tuple, result))


def verify(matrix, symmetric_candidates=()):
    n = len(matrix)
    edges = disagreements(matrix)
    odd_components = sum(len(group) % 2 for _, group in components(edges))
    result = symmetrize(matrix, set(range(n)))
    assert row_sums(result) == row_sums(matrix)
    assert not disagreements(result)
    assert len(edges) + odd_components == distance(matrix, result)
    assert sum(result[i][i] != matrix[i][i] for i in range(n)) == odd_components
    for i in range(n):
        for j in range(i):
            if (i, j) not in edges:
                assert result[i][j] == matrix[i][j]
    if symmetric_candidates:
        assert min(distance(matrix, b) for b in symmetric_candidates) == distance(matrix, result)


def symmetric_by_sums(n):
    values = defaultdict(list)
    entries = list(combinations_with_replacement(range(n), 2))
    for bits in product((0, 1), repeat=len(entries)):
        matrix = [[0] * n for _ in range(n)]
        for (i, j), bit in zip(entries, bits):
            matrix[i][j] = matrix[j][i] = bit
        values[row_sums(matrix)].append(tuple(map(tuple, matrix)))
    return values


def balanced_sample(n, rng):
    matrix = [[0] * n for _ in range(n)]
    used = set()
    for _ in range(3 * n):
        cycle = rng.sample(range(n), rng.randrange(3, min(n, 9) + 1))
        arcs = list(zip(cycle, cycle[1:] + cycle[:1]))
        pairs = {frozenset(arc) for arc in arcs}
        if not used.isdisjoint(pairs):
            continue
        used.update(pairs)
        for i, j in arcs:
            matrix[i][j] = 1
    for i, j in combinations_with_replacement(range(n), 2):
        if frozenset((i, j)) not in used:
            matrix[i][j] = matrix[j][i] = rng.randrange(2)
    return tuple(map(tuple, matrix))


def main():
    for n in range(1, 5):
        candidates = symmetric_by_sums(n)
        count = 0
        for bits in product((0, 1), repeat=n * n):
            matrix = tuple(bits[i:i + n] for i in range(0, n * n, n))
            if row_sums(matrix) != row_sums(tuple(zip(*matrix))):
                continue
            verify(matrix, candidates[row_sums(matrix)])
            if n <= 3:
                edges = disagreements(matrix)
                for allowed_bits in product((0, 1), repeat=n):
                    allowed = {i for i, can_edit in enumerate(allowed_bits) if can_edit}
                    result = symmetrize(matrix, allowed)
                    feasible = any(
                        all(b[i][i] == matrix[i][i] for i in range(n) if i not in allowed)
                        and all(b[i][j] == matrix[i][j] for i in range(n) for j in range(i)
                                if (i, j) not in edges)
                        for b in candidates[row_sums(matrix)]
                    )
                    assert (result is not None) == feasible
                    if result is not None:
                        assert result in candidates[row_sums(matrix)]
                        assert all(result[i][i] == matrix[i][i] for i in range(n)
                                   if i not in allowed)
            count += 1
        print(f'n={n}: {count} balanced matrices, exact minimum checked')

    rng = Random(321728)
    for _ in range(240):
        n = rng.randint(5, 30)
        verify(balanced_sample(n, rng))
    print('240 seeded balanced samples on 5–30 vertices, construction checked')


if __name__ == '__main__':
    main()
