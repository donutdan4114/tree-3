"""Test the one-cover replay. Use --full for the larger pool."""
import sys
from functools import cache
from itertools import combinations_with_replacement as pairs, product

from five_upper import leaf, star, root, size, emb, match, up


def test(d):
    b = d + 2
    E = star(d+1)
    Y = root(up(leaf), *star(d-1))
    B = root(up(leaf), up(leaf), *star(d-2))
    ext = (B, up(Y), root(up(leaf, 2), *star(d-1)), root(star(2), *star(d-1)))
    pool = (Y, *ext, up(Y, 2), root(Y, leaf), root(Y, Y))
    strict = tuple(map(lambda p: root(*p), pairs(ext, 2)))
    R = up(root(Y, B), 3)
    assert size(R) == 2*b+5

    def middle(T):
        return emb(Y, T) and not emb(E, T)

    @cache
    def code(W):
        if W == leaf:
            return star(d-1)
        if len(W) >= d:
            assert all(t == leaf for t in W)
            return root(up(leaf, len(W)-d+1), *star(d-1))
        return root(*map(code, W))

    uppers = (E, up(E), root(E, leaf), root(E, up(leaf)),
              root(E, star(2)), root(E, up(leaf, 2)))
    sample = set(uppers + (star(d+2), root(E, E), root(E, star(d+2)),
                           root(E, up(E)), root(E, up(E,3))))
    sample.update(up(W) for W in uppers)
    assert all(emb(E, W) and not emb(Y, W) for W in sample)
    if '--full' not in sys.argv:
        sample = set(uppers)
        uppers = uppers[:2]
    m = 0
    for D in ext:
        res = [p for p in pairs(pool, 2) if not any(emb(D, x) for x in p)]
        G = root(D, B)
        for L in uppers:
            h = size(L)
            s = h+2*b+1
            assert 20*b*b+3*b+2 >= d*(s+1)+4*s
            cover = up(L)
            items = []
            for W,(T,V) in product(sample,res):
                if not emb(L,W):
                    continue
                Z = root(R, root(G, code(W), root(G,T,V)))
                Q = up(Z,d-1)
                assert middle(Q)
                assert h+b+size(Q) <= b+size(R)+size(Q)
                assert b+size(R)+size(Q) <= d*(size(W)+size(T)+size(V))+4*s
                assert not match(root(cover,Y,Y),root(L,Y,Q))
                assert all(not match(root(L,*p),root(L,Y,Q)) for p in strict)
                items.append((root(W,T,V),root(L,Y,Z),root(L,Y,Q)))
            for (x,q,_),(y,_,r) in product(items,repeat=2):
                assert not match(q,r) or match(x,y)
                m += 1
            emb.cache_clear()
            match.cache_clear()
    print('degree', d, m, 'upper comparisons')


if __name__ == '__main__':
    for d in (4, 6, 8):
        test(d)
