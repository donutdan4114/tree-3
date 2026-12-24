"""Fourth and fifth triple comparisons. Compressed leaf multiplicities."""
from functools import cache
from itertools import product, combinations_with_replacement

leaf=(0,())
def node(*nonleaves,tips=0):
    assert leaf not in nonleaves
    return (tips,tuple(sorted(nonleaves)))
def star(n):return node(tips=n-1)
def unary(t):return node(t)
def path(n):return star(2) if n==2 else unary(path(n-1))
@cache
def sz(t):return 1+t[0]+sum(map(sz,t[1]))
@cache
def le(x,y):
    if x==leaf:return True
    # a nonleaf can dive only into a nonleaf child
    if any(le(x,v) for v in y[1]):return True
    # after matching nonleaves the unused target children all take tips
    return x[0]+len(x[1])<=y[0]+len(y[1]) and mat(x[1],y[1])
@cache
def mat(a,b):
    if not a:return True
    return any(le(a[0],t) and mat(a[1:],b[:i]+b[i+1:]) for i,t in enumerate(b))
def trial(b):
    E=star(b)
    Z=star(b+1)
    Y=node(path(2),tips=b-3)
    assert sz(Y)==b
    u=unary(E)
    v=unary(u)
    w=unary(v)
    A=node(E,tips=1)
    B=node(E,tips=2)
    C=node(E,tips=3)
    D=node(E,path(2))
    F=node(E,star(3))
    G=node(E,path(3))
    assert sz(F)==sz(G)==b+4
    for t in (u,v,w,A,B,C,D,F,G):
        assert le(E,t) and not le(Z,t) and not le(Y,t) and le(u,t)
    # one fixed pair inside each new term (Y,Y)
    def triple(x,y):return mat(x,y)
    counts=[]
    middle=[Y,unary(Y),node(path(2),path(2),tips=b-4),node(path(3),tips=b-3),node(star(3),tips=b-3)]
    assert all(le(Y,t) and not le(E,t) for t in middle)
    pairs=list(combinations_with_replacement(middle,2))
    for init,old,new,transfer in [(3*b+2,(A,w),(v,B,D),[(v,A),(u,u)]),(3*b+3,(D,C),(B,F,G),[(B,D)])]:
        for seq in (old,new):
            assert all(sz(t)+2*b<=init+j for j,t in enumerate(seq))
            assert not any(le(x,y) for j,x in enumerate(seq) for y in seq[j+1:])
        for x,y in transfer:
            assert sz(x)==sz(y)
            assert not any(le(t,x) for t in old)
            assert not any(le(t,y) for t in new)
        cases=[((x,*p),(y,*p)) for (x,y),p in product(transfer,pairs)]
        for old1,new1 in cases:
            for old2,new2 in cases:
                assert triple(old1,old2)==triple(new1,new2)
        counts.append(len(cases)**2)
    # auxiliary exclusions for the second exchange
    for t in (B,F,G,D):
        assert not le(v,t) and le(A,t) and sz(t)>sz(A)
    return counts
for b in (7,8,9,10,11,12,2**48):print(b,trial(b))
