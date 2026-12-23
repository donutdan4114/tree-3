#!/usr/bin/env python3
"""Reproduce the finite checks and the conditional jump in ResearchAutomata.md."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from check_opening import embeds as exhaustive, examples


def node(c, *children):
    return c, tuple(sorted(children))


Z, O = node(0), node(1)
edge00, edge01 = node(0, Z), node(0, O)
fan011 = node(0, O, O)


@cache
def size(t):
    return 1 + sum(map(size, t[1]))


@cache
def embeds(s, t):
    """Root match via a bipartite matching, with an alternative dive."""
    if size(s) > size(t):
        return False
    a, u = s
    b, v = t
    if a == b and len(u) <= len(v):
        owners = {}

        def place(i, tried):
            for j, child in enumerate(v):
                if j not in tried and embeds(u[i], child):
                    tried.add(j)
                    if j not in owners or place(owners[j], tried):
                        owners[j] = i
                        return True
            return False

        if all(place(i, set()) for i in range(len(u))):
            return True
    return any(embeds(s, c) for c in v)


def chain(n, t):
    for _ in range(n):
        t = node(1, t)
    return t


def mixed_moves():
    # All contain 101. Reserve 101 itself as the final cut.
    yield node(1, node(0, node(1, O)))
    yield node(1, node(1, edge01))
    turn = 6
    for r in (2, 1):
        for b in reversed(range(turn - 2*r)):
            for c in reversed(range(turn - 2*r - b)):
                if r == 1 and b == c == 0:
                    return
                yield node(1, *(edge01,)*r, *(Z,)*b, *(O,)*c)
                turn += 1


def caps(h, H):
    """Forbid everything outside (degree ≤3, height ≤h) or (≤2, ≤H)."""
    assert 1 <= h < H
    fork3 = node(1, O, O, O)
    patterns = {node(1, O, O, O, O), chain(H + 1, O)}
    for i in range(h+1):
        rest = chain(h-i, O)
        patterns.add(chain(i, node(1, O, O, rest)))
        patterns.add(chain(i, node(1, fork3, rest)))
    minimal = [t for t in sorted(patterns)
               if not any(s != t and embeds(s, t) for s in patterns)]
    return [node(0, t) for t in minimal]


@cache
def stats(t):
    kids = list(map(stats, t[1]))
    return (max([len(kids)] + [d for d, _ in kids]),
            max([0] + [h + 1 for _, h in kids]))


@cache
def species(d, h):
    return 1 if h == 0 else comb(species(d, h-1)+d, d)


def full_size(d, h):
    return 1 + sum(d**i for i in range(h+1))  # extra zero


def histogram(h, H):
    left, right = full_size(3, h), full_size(2, H)
    both = species(2, h)
    result = Counter()
    result[left] += species(3, h) - both
    result[right] += species(2, H) - both
    result[max(left, right)] += both
    return +result


def jump(turn, hist, spent=0):
    """Return first turn with no affordable maximum, ignoring previous cuts."""
    ready = sum(count for capacity, count in hist.items() if capacity <= turn)
    assert ready >= spent
    reached = turn + ready - spent
    for capacity, count in sorted(hist.items()):
        if capacity <= turn:
            continue
        # If earlier releases get us to this capacity, use the entire bucket.
        if capacity > reached:
            break
        reached += count
    return reached


def check_prefix():
    h, H = 5, 10
    cuts = caps(h, H)
    first = full_size(3, h)
    mixed = list(mixed_moves())
    n = first - 4 - len(cuts) - 1
    assert 2 <= n <= len(mixed)
    cut101 = node(1, edge01)
    assert all(embeds(cut101, x) for x in mixed[:n])
    play = mixed[:n] + [cut101] + cuts
    assert len(play) + 4 == first
    for turn, t in enumerate(play, 4):
        assert size(t) <= turn and embeds(Z, t)
        assert not embeds(edge00, t) and not embeds(fan011, t)
    assert all(not embeds(x, y) for x, y in combinations(play, 2))
    hist = histogram(h, H)
    end = jump(first, hist)
    assert end == first + sum(hist.values())
    assert jump(first - 1, hist) == first - 1
    print(f'D prefix: {len(play)} moves, {n} mixed, then 101 and {len(cuts)} root cuts.')
    print(f'Capacity {first}: {hist[first]:,} ready.')
    print(f'Capacity {full_size(2, H)}: {hist[full_size(2, H)]:,} more.')
    print(f'Jump over {sum(hist.values()):,} trees. Next turn {end:,}.')


def check_small_caps():
    from profile_experiment import trees

    @cache
    def green(t):
        return node(1, *map(green, t))

    checked = 0
    for h, H in ((1, 2), (2, 3), (3, 5), (5, 10)):
        cuts = caps(h, H)
        for n in range(1, 12):
            for t in trees(n):
                x = green(t)
                d, k = stats(x)
                assert ((d <= 3 and k <= h) or (d <= 2 and k <= H)) == (
                    not any(embeds(p, node(0, x)) for p in cuts))
                checked += 1
    # Exhaustive histogram for small rectangles with complete trees of
    # at most 7 green vertices. Every affordable payload is represented.
    h, H = 1, 2
    cuts = caps(h, H)
    allowed = [node(0, green(t)) for n in range(1, 8) for t in trees(n)
               if not any(embeds(p, node(0, green(t))) for p in cuts)]
    measured = Counter(max(size(y) for y in allowed if embeds(x, y)) for x in allowed)
    assert measured == histogram(h, H)
    print(f'Checked {checked:,} payload/cut families and one exhaustive histogram.')


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def check_compaction():
    # A finite D game. The two optimizers have distinct state encodings.
    cap = 6
    trees = [t for n in range(1, cap + 1) for t in examples(n, edge00, fan011)]
    rank = {1 << i: size(t) for i, t in enumerate(trees)}
    full = (1 << len(trees)) - 1
    layer = [sum(x for x in rank if rank[x] == k) for k in range(cap+1)]
    up = {}
    for i, x in enumerate(trees):
        row = 0
        for j, y in enumerate(trees):
            yes = embeds(x, y)
            assert yes == exhaustive(x, y)
            row |= int(yes) << j
        up[1 << i] = row

    @cache
    def direct(turn, left):
        if turn >= cap:
            return turn + left.bit_count()
        # Insert an affordable extension before any nonmaximal proposal.
        affordable = left & sum(layer[:turn+1])
        return max([turn] + [direct(turn+1, left & ~up[x]) for x in bits(affordable)
                             if affordable & up[x] == x])

    @cache
    def compact(turn, left, spent):
        hist = Counter((left & up[x]).bit_length() for x in bits(left))
        capacities = Counter()
        for j, count in hist.items():
            capacities[rank[1 << (j-1)]] += count
        nxt = jump(turn, capacities, spent)
        used = spent + nxt - turn
        assert sum(v for k, v in capacities.items() if k <= nxt) == used
        if nxt > cap or left.bit_count() == used:
            assert left.bit_count() == used
            return nxt
        return max(compact(nxt+1, left & ~up[x], used) for x in bits(left & layer[nxt]))

    cases = 0
    for t in range(1, cap+1):
        assert compact(t, full, 0) == direct(t, full)
        cases += 1
    for x in bits(layer[4]):
        left = full & ~up[x]
        assert compact(5, left, 0) == direct(5, left)
        cases += 1
    print(f'Capped D: {len(trees)} types, {cases} endpoint comparisons. '
          f'Best length from 4 is {compact(4, full, 0)-4}.')


def marker(k):
    return node(0, chain(k - 1, O))


def encode_j(x, root=True):
    if not x[0]:
        return marker(size(x))
    plus = [t for t in x[1] if t[0]]
    arms = [encode_j(t, False) for t in plus]
    marks = [marker(size(t)) for t in x[1] if not t[0]]
    if marks and len(plus) <= 1:
        bundle = O
        for mark in reversed(marks):
            bundle = node(1, mark, bundle)
        arms.extend([bundle, Z])
        if not plus:
            arms.extend([O, O])
        elif not embeds(Z, plus[0]):
            arms.append(O)
    else:
        arms.extend(marks)
    if not arms:
        arms = [O]*3
    if root and len(arms) == 1:
        arms.append(O)
    return node(1, *arms)


def prefix_j():
    yield node(0, node(1, O, O))
    yield node(1, Z, Z, Z, Z)
    yield node(1, Z, Z, Z, node(1, O))
    yield node(1, edge01, edge01, Z, O)
    for c in range(3, 0, -1):
        yield node(1, edge01, Z, Z, *(O,)*c)
    for c in range(7, 0, -1):
        yield node(1, Z, Z, Z, *(O,)*c)
    for k in range(12, 0, -1):
        yield node(1, marker(k), edge01, edge01)


def check_j(cap=6):
    prefix = list(prefix_j())
    assert len(prefix) == 26
    for turn, t in enumerate(prefix, 4):
        assert size(t) <= turn and embeds(Z, t)
        assert not embeds(edge00, t) and not embeds(fan011, t)
    assert all(not embeds(x, y) for x, y in combinations(prefix, 2))
    for pat in (node(1, Z, Z, O), node(1, Z, O, O)):
        inputs = [t for n in range(1, cap + 1)
                  for t in examples(n, edge01, node(0, edge00), pat)]
        coded = {t: encode_j(t) for t in inputs}
        for t, base in coded.items():
            large = chain(4, base)
            assert size(large) <= 5*size(t) + 5 and embeds(Z, large)
            assert not embeds(edge00, large) and not embeds(fan011, large)
            assert not any(embeds(p, large) for p in prefix)
            for s, small in coded.items():
                assert not embeds(small, large) or exhaustive(s, t), (s, t)
        print(f'J: {len(inputs)} inputs, {len(inputs)**2:,} ordered pairs through rank {cap}.')
        embeds.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so assertions remain enabled')
    check_small_caps()
    check_compaction()
    check_prefix()
    check_j()
