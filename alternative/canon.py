"""Independent canonical form and automorphism count for small vertex-coloured graphs.
Individualisation-refinement with twin pruning. Written from scratch (not ported from the repo).
Graph: n, adj = list of int bitmasks, col0 = list of initial colours (ints)."""

def _nbrs(adj):
    out = []
    for a in adj:
        l = []
        while a:
            b = a & -a
            l.append(b.bit_length() - 1)
            a ^= b
        out.append(l)
    return out

def refine(nb, col):
    k = len(set(col))
    while True:
        sigs = [(col[v], tuple(sorted(col[u] for u in nb[v]))) for v in range(len(col))]
        uniq = sorted(set(sigs))
        if len(uniq) == k:
            r = {s: i for i, s in enumerate(uniq)}
            return [r[s] for s in sigs]
        r = {s: i for i, s in enumerate(uniq)}
        col = [r[s] for s in sigs]
        k = len(uniq)

def twin_classes(adj, col0):
    n = len(adj)
    cls = list(range(n))
    for u in range(n):
        for v in range(u):
            if col0[u] == col0[v] and (adj[u] & ~(1 << v)) == (adj[v] & ~(1 << u)):
                cls[u] = cls[v] if cls[v] == v else cls[v]
                break
    # normalise to class representative = smallest member
    rep = {}
    for u in range(n):
        r = cls[u]
        while cls[r] != r:
            r = cls[r]
        cls[u] = r
    # sanity: every pair in a class is a twin pair
    groups = {}
    for u in range(n):
        groups.setdefault(cls[u], []).append(u)
    for g in groups.values():
        for i in range(len(g)):
            for j in range(i):
                u, v = g[i], g[j]
                assert (adj[u] & ~(1 << v)) == (adj[v] & ~(1 << u))
    return cls

def _leaf(adj, col0, col):
    n = len(adj)
    order = sorted(range(n), key=lambda v: col[v])
    pos = [0] * n
    for i, v in enumerate(order):
        pos[v] = i
    rows = []
    for v in order:
        a = adj[v]; r = 0
        while a:
            b = a & -a
            r |= 1 << pos[b.bit_length() - 1]
            a ^= b
        rows.append(r)
    return (tuple(col0[v] for v in order), tuple(rows))

def canon(adj, col0=None, count=False):
    """Return canonical code (and |Aut| if count=True)."""
    n = len(adj)
    if col0 is None:
        col0 = [0] * n
    nb = _nbrs(adj)
    tw = twin_classes(adj, col0)
    def rec(col):
        col = refine(nb, col)
        cells = {}
        for v, c in enumerate(col):
            cells.setdefault(c, []).append(v)
        target = None
        for c in sorted(cells):
            if len(cells[c]) > 1:
                target = cells[c]; break
        if target is None:
            return _leaf(adj, col0, col), 1
        reps = {}
        for v in target:
            reps.setdefault(tw[v], []).append(v)
        best = None; cnt = 0
        for members in reps.values():
            v = members[0]
            new = [2 * c + (1 if (c == col[v] and u != v) else 0) for u, c in enumerate(col)]
            code, k = rec(new)
            k *= len(members)
            if best is None or code < best:
                best, cnt = code, k
            elif code == best:
                cnt += k
        return best, cnt
    code, k = rec(list(col0))
    return (code, k) if count else code
