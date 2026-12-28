"""Verify the cut premises, without a graph generator or numeric libraries.

The graph stored is the complement H on the active points of Q. A bit
represents a cut. Its available capacity is the number of further internal
pairs we can remove from Q before the required minimum would fail.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from canon import canon


def verify(n, t, target):
    pairs = list(combinations(range(n), 2))
    cap = [0] * (target + 1)
    same = {xy: 0 for xy in pairs}
    # Each bipartition once, with the last point in side zero.
    for a in range(1 << (n - 1)):
        k = a.bit_count()
        allowance = comb(k, 2) + comb(n-k, 2) - t
        assert allowance >= 0
        if allowance >= target:
            continue
        cap[allowance] |= 1 << a
        for x, y in pairs:
            if ((a >> x) ^ (a >> y)) & 1 == 0:
                same[x, y] |= 1 << a
    level = {(0,) * n}
    counts = [1]
    for e in range(target):
        new = set()
        for h in level:
            # For each cut, move its bit down one slot per internal H-edge.
            buckets = cap.copy()
            for x, y in pairs:
                if h[x] >> y & 1:
                    mask = same[x, y]
                    assert not (mask & buckets[0])
                    for j in range(target):
                        buckets[j] ^= (buckets[j] | buckets[j+1]) & mask
            # Any such Q is covered by the degree-cost line as well.
            if t == 21:
                size = len(pairs) - e
                full = h.count(0) if n == 12 else 0
                assert 194 + 2 * full <= 4 * size
                if n == 11:
                    assert max(v.bit_count() for v in h) <= 4
            # Test only one pair per orbit under swapping twins.
            for x, y in pairs:
                if (h[x] >> y & 1) or same[x, y] & buckets[0]:
                    continue
                if h[x].bit_count() >= n-6 or h[y].bit_count() >= n-6:
                    continue
                if any(z != y and not ((h[z]^h[x]) & ~((1 << z)|(1 << x))) for z in range(x)):
                    continue
                if any(z != x and not ((h[z]^h[y]) & ~((1 << z)|(1 << y))) for z in range(y)):
                    continue
                a = list(h)
                a[x] |= 1 << y
                a[y] |= 1 << x
                new.add(canon(a)[1])
        level = new
        counts.append(len(level))
        if not level:
            break
    print(n, t, target, counts, flush=True)
    return level


if __name__ == "__main__":
    for n, t, target in [(11,21,5), (12,23,13), (12,25,11), (12,21,16)]:
        level = verify(n,t,target)
        if level:
            raise SystemExit("surviving graph")
