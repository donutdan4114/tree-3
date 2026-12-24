"""Finite checks of the t+2 layer arguments. No computation of optimal moves."""
from functools import lru_cache
from itertools import combinations_with_replacement


@lru_cache(None)
def shapes(n):
    def forest(left, smallest):
        if not left:
            yield ()
        for k in range(smallest, left + 1):
            for child in shapes(k):
                for rest in forest(left - k, k):
                    yield tuple(sorted((child,) + rest))
    return tuple(sorted(set(forest(n - 1, 1))))


@lru_cache(None)
def prune(a):
    # None is the disappearance of a leaf.
    if not a:
        return frozenset({None})
    out = set()
    if len(a) == 1:
        out.add(a[0])
    for i, child in enumerate(a):
        for new in prune(child):
            out.add(tuple(sorted(a[:i] + a[i+1:] + (() if new is None else (new,)))))
    return frozenset(out)


def layer(m, excess):
    def subsets(slots, left, smallest):
        if slots == 0:
            if left == 0:
                yield ()
            return
        for k in range(smallest, left // slots + 1):
            for a in shapes(3 + k):
                for rest in subsets(slots-1, left-k, k):
                    yield tuple(sorted(rest + (a,)))
    return sorted(set(subsets(m, excess, 0)))


def extensions(lo, hi):
    ix = {a:i for i, a in enumerate(lo)}
    out = [set() for _ in lo]
    for j, y in enumerate(hi):
        for l, arm in enumerate(y):
            for p in prune(arm):
                z = tuple(sorted(y[:l] + y[l+1:] + (p,)))
                if z in ix:
                    out[ix[z]].add(j)
    return out


def check(m, r):
    k = m*3 + (1 if m == 2 else 0) + r
    lo, middle, hi = (layer(m,r+i) for i in range(3))
    first = extensions(lo, middle)
    second = extensions(middle,hi)
    # Integer bit vectors for low-time intersections and equality.
    sup = [sum(1 << z for z in zs) for zs in second]
    pairs = 0
    deficient = 0
    min_available = 100000
    # Test each possible first move, including non-optimal choices.
    for i, x in enumerate(first):
        blocked = 0
        for y in x:
            blocked |= sup[y]
        seen = set()
        for j, sy in enumerate(sup):
            if j in x:
                continue
            pairs += 1
            live = sy & ~blocked
            assert live, (m,r,i,j,'all extensions blocked')
            assert live not in seen, (m,r,i,j,'same live upper sets')
            seen.add(live)
        for j, e in enumerate(first):
            if i == j:
                continue
            n = len(e-x)
            assert n > 0
            min_available = min(min_available, n)
            if n < 2:
                deficient += 1
                assert r == 0 and len(x-e)>1, (m,r,i,j,n)
    print(('Pair' if m==2 else 'Three'), k, len(lo), len(middle), len(hi), pairs, min_available, deficient, flush=True)


if __name__ == '__main__':
    print('game t count_t count_t+1 count_t+2 pairs min_available deficient')
    for m in [2,3]:
        for r in range(6):
            check(m,r)
