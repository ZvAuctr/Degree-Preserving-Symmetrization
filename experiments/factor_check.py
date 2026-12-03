"""Independent ordinary graph-factor oracle, with an exterior editable diagonal."""
from collections import defaultdict, deque
from itertools import combinations

for n in (4, 5, 6):
    edges = list(combinations(range(n), 2))
    triangle = {edges.index(pair) for pair in ((0, 1), (1, 2), (0, 2))}
    agreeing = [i for i in range(len(edges)) if i not in triangle]
    factors = defaultdict(list)
    for mask in range(1 << len(edges)):
        degrees = [0]*n
        for i,(u,v) in enumerate(edges):
            if mask >> i & 1:
                degrees[u] += 1
                degrees[v] += 1
        factors[tuple(degrees)].append(mask)
    worst = 0
    feasible = 0
    for bits in range(1 << len(agreeing)):
        old = sum(((bits >> k) & 1) << i for k,i in enumerate(agreeing))
        target = [int(i < 3) for i in range(n)]
        for i in agreeing:
            if old >> i & 1:
                u,v = edges[i]
                target[u] += 1
                target[v] += 1
        for diag in (0,1):
            needed = target.copy()
            needed[-1] += 2*diag-1
            costs = [4+2*sum((mask^old)>>i & 1 for i in agreeing)
                     for mask in factors[tuple(needed)]]
            colors = {pair: (old >> i) & 1 for i, pair in enumerate(edges)}
            states = {(u, colors[w, u]) for w in range(3) for u in range(3,n)}
            queue = deque((u,b,1) for u,b in states)
            predicted = None
            while queue:
                u,b,length = queue.popleft()
                if u == n-1 and b != diag:
                    predicted = 4+2*length
                    break
                for v in range(3,n):
                    if u == v:
                        continue
                    color = colors[min(u,v),max(u,v)]
                    if color != b and (v,color) not in states:
                        states.add((v,color))
                        queue.append((v,color,length+1))
            assert predicted == min(costs,default=None)
            if costs:
                feasible += 1
                worst = max(worst,min(costs))
    assert worst == 2*n-2
    print(n,feasible,worst)
