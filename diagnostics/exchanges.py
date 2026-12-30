"""Diagnostic vectors for FINAL-SEARCH.md, section 6. No SAT solver and no tree data are read."""
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import or_


def points(s):
    return [x for x in range(s.bit_length()) if (s >> x) & 1]


def canonical(rows):
    # A row's degree in the intersection graph determines its group.
    degree = {u: sum(bool(u & v) for v in rows) - 1 for u in rows}

    def visit(rest, cells):
        if not rest:
            return ()
        group = min(degree[t] for t in rest)
        choices = []
        for t in rest:
            if degree[t] != group:
                continue
            k = start = 0
            new = []
            for block in cells:
                inside, outside = block & t, block - (block & t)
                k += ((1 << inside.bit_count()) - 1) << start
                start += block.bit_count()
                new.extend(x for x in (inside, outside) if x)
            choices.append((k, t, new))
        bitmask = min(z[0] for z in choices)
        return (bitmask,) + min(visit(rest - {t}, new)
                                for k, t, new in choices if k == bitmask)

    return visit(rows, [reduce(or_, rows)])


def energy(rows):
    return sum((u & v).bit_count() for u, v in combinations(rows, 2))


def connected(rows):
    part = {min(rows)}
    while True:
        other = {t for t in rows if any(t & u for u in part)}
        if part == other:
            return part == rows
        part = other


def vector(line, depth):
    J = frozenset(line)
    S = reduce(or_, J)
    if S != (1 << S.bit_length()) - 1:
        raise ValueError('Expected consecutive point labels')
    if len(J) != 10 or any(t.bit_count() != 3 for t in J):
        raise ValueError('Expected ten distinct triples')
    if not connected(J) or any((u & v).bit_count() >= 2 for u, v in combinations(J, 2)):
        raise ValueError('Expected a connected packing')
    code = canonical(J)
    E = energy(J)
    touch = {}
    for a, b, c in combinations(points(S), 3):
        t = 2**a + 2**b + 2**c
        if t not in J:
            hit = {u for u in J if (u & t).bit_count() >= 2}
            if hit:
                touch[t] = hit
    banned = set()
    conflict = set()
    counts = []
    example = {}

    def walk(w, prefix, hit, todo, count):
        if len(prefix) < w:
            for i, t in enumerate(todo):
                if t in banned or any((u & t).bit_count() >= 2 or (u, t) in conflict
                                      for u in prefix):
                    continue
                new = hit | touch[t]
                if len(new) <= w:
                    walk(w, prefix + (t,), new, todo[i+1:], count)
            return
        L = (J - hit) | set(prefix)
        lost = (S ^ reduce(or_, L)).bit_count()
        e = energy(L)
        if len(hit) < w:
            reason = 'larger'
        elif not connected(L):
            reason = 'disconnected'
        elif e < E + lost:
            reason = 'energy'
        elif not lost and e == E and canonical(L) < code:
            reason = 'tie'
        else:
            return
        example.setdefault((w, reason), prefix)
        count[reason] += 1
        if w == 1:
            banned.add(prefix[0])
        if w == 2:
            conflict.add(prefix)

    for w in range(1, depth+1):
        count = Counter()
        walk(w, (), set(), sorted(touch), count)
        counts.append(sum(count.values()))
    return code, E, len(touch), counts, example


def check():
    a = (7, 25, 42, 76, 400, 672, 832, 1216, 1312, 1552)
    b = a[:-1] + (1537,)
    swapped = (set(a) - {400}) | {385}
    if not (canonical(swapped) == b < a and connected(swapped) and energy(swapped) == 27):
        raise ValueError('Failed the rank comparison')
    # Reversing all eleven point labels and row order preserves the code.
    for row in (a, b):
        reflected = {sum(1 << (10 - x) for x in points(t)) for t in reversed(row)}
        if canonical(reflected) != row:
            raise ValueError('Failed relabelling')
    for tag, row, candidates, counts in (
            (23128, a, 151, [6, 159, 1029]),
            (35593, b, 147, [4, 115, 935, 42997])):
        code, e, size, got, examples = vector(row, len(counts))
        if (code, e, size, got) != (row, 27, candidates, counts):
            raise ValueError((tag, code, e, size, got))
        if tag == 23128 and (examples[1, 'tie'] != (385,) or examples[2, 'larger'] != (22, 37)):
            raise ValueError('Failed the exchange examples')
        print(tag, 'energy', e, 'candidates', size, 'exchange counts', got, flush=True)


if __name__ == '__main__':
    check()
