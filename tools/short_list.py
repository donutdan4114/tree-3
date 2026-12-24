"""Finite check on the seven, six and two formal second-row lists.

The third moves pass the earlier two delay tests. No assumption about
the best finite loss carrying over to an uncapped optimum is made.
"""
from collections import Counter
from after_stars import survives
from compressed import adj, covers, insert, leaf, records, star, triple, up


def check():
    m = 2**48 - 1
    a, e, z = star(m), star(m+1), star(m+2)
    x, y = up(a), insert(records[a], up(leaf), leaf)
    first = triple(a, e, e)
    rows = [triple(x, x, x), triple(y, y, y), triple(e, x, x), triple(e, x, y),
            triple(e, y, y), triple(a, z, x), triple(a, z, y)]
    a1 = covers(first)
    a2 = adj(a1)
    a3 = adj(a2)
    base = adj(adj(adj({triple(a, a, a)})))
    assert set(rows) <= base - a1
    third = adj(base) - a2
    pool = {r for r in third if survives(r, m)}
    assert (len(a1), len(a2), len(a3), len(third), len(pool)) == (6, 30, 133, 223, 75)
    # Incidence in both directions. No labels or IDs depend on hash order.
    questions = {}
    for q in third:
        pred = covers(q, forward=False)
        group = {i for i, r in enumerate(rows) if q in covers(r)}
        assert group == {i for i, r in enumerate(rows) if r in pred}
        questions[q] = frozenset(group)
    sets = Counter(v for v in questions.values() if v)
    assert sum(sets.values()) == 40
    assert sum(k for v, k in sets.items() if v - {0}) == 37
    assert [sets[frozenset({i})] for i in range(7)] == [3, 4, 3, 7, 4, 5, 6]

    # One first question splits the seven cases into three and four.
    q0, q1, q2 = triple(z, x, y), triple(e, x, up(y)), triple(z, y, y)
    assert questions[q0] == {3, 5, 6}
    assert questions[q1] == {2, 3}
    assert questions[q2] == {4, 6}
    assert questions[triple(y, y, insert(records[e], up(leaf), leaf))] == {1, 4}
    assert questions[triple(x, x, up(x))] == {0}
    assert {v for v in sets if len(v) >= 3} == {frozenset({3, 5, 6})}
    # Three fixed bits for rows 1 through 6. Row zero needs a fourth bit.
    signatures = [tuple(int(i in questions[q]) for q in (q0, q1, q2)) for i in range(7)]
    assert signatures == [(0,0,0), (0,0,0), (0,1,0), (1,1,0), (0,0,1), (1,0,0), (1,0,1)]
    print("Signatures in order XXX, YYY, EXX, EXY, EYY, AZX, AZY:", signatures)

    # The two remaining possibilities agree on all but ten high shapes.
    path = up(leaf)
    g = insert(records[e], path, leaf)
    variants = {up(y), insert(records[y], up(path), path),
                insert(records[y], star(3), path), insert(records[y], path, leaf)}
    common = a2 | {triple(y, y, g)}
    left = {triple(y, y, r) for r in variants}
    right = {triple(e, y, r) for r in variants} | {q2, triple(up(e), y, y)}
    assert (len(common), len(left), len(right)) == (31, 4, 6)
    assert a2 | covers(rows[1]) == common | left
    assert a2 | covers(rows[4]) == common | right
    assert len(common | left | right) == 41
    assert len(third | a2) == 253 and len(third - common - left - right) == 212
    print("High triples at t+2: 212 always present, 31 always absent, 10 conditional on ZYY.")

    table = []
    pairs = {}
    for i, r in enumerate(rows):
        extra = covers(r) - a2
        assert {q for q, g in questions.items() if i in g} == extra
        blocked2 = len(a2 | covers(r))
        blocked3 = a3 | adj(covers(r))
        losses = {}
        for w in pool - extra:
            counts = (len(a1), blocked2, len(blocked3 | covers(w)))
            losses[w] = sum(counts)
            pairs[i, w] = counts
        table.append((blocked2, len(losses), min(losses.values()), max(losses.values())))
    assert table == [(34, 71, 201, 211), (35, 70, 211, 220), (36, 69, 216, 224),
                     (40, 65, 248, 256), (37, 68, 225, 234), (38, 67, 226, 235),
                     (39, 66, 232, 242)]
    print("Omissions at t+2, compatible rows, minimum and maximum total:", table)
    assert len(pairs) == 476
    rest = {p: counts for p, counts in pairs.items() if p[0] != 0}
    assert len(rest) == 405
    best = {p: counts for p, counts in rest.items() if sum(counts) == 211}
    assert best == {(1, triple(z, x, x)): (6, 35, 170),
                    (1, triple(z, y, y)): (6, 35, 170)}
    print("Six second rows, 405 compatible pairs. Loss range 211 through 256.")
    print("The two minimizers have second row YYY and third row ZXX or ZYY.")
    print("No claim of optimal attainability.")


if __name__ == "__main__":
    check()
