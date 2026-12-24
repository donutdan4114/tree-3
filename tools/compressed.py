"""Independent finite boundary audit for the cap t+3 draft.
Children are multisets of (interned identifier, multiplicity), where
multiplicity is an arbitrary precision integer. No repository imports.
"""
from functools import cache, lru_cache
from collections import Counter

records=[]
size=[]

@cache
def intern(rec):
    key=len(records)
    records.append(rec)
    size.append(1+sum(size[c]*n for c,n in rec))
    return key

leaf=intern(())
def star(n):
    return intern(((leaf,n-1),))
def up(c):
    return intern(((c,1),))

def insert(rec, new, remove=None):
    d=Counter(dict(rec))
    if remove is not None:
        d[remove]-=1
        if not d[remove]:
            del d[remove]
    if new is not None:
        d[new]+=1
    return intern(tuple(sorted(d.items())))

@cache
def next_arm(c):
    # Grow at a vertex, or add an intermediate node above that vertex
    r=records[c]
    a={up(c),insert(r,leaf)}
    for child,n in r:
        for x in next_arm(child):
            a.add(insert(r,x,child))
    assert all(size[j]==size[c]+1 for j in a)
    return frozenset(a)

@cache
def prev_arm(c):
    r=records[c]
    if not r:
        return frozenset({None})
    a=set()
    if len(r)==1 and r[0][1]==1:
        a.add(r[0][0])
    for q,n in r:
        for j in prev_arm(q):
            a.add(insert(r,j,q))
    assert all(size[j]==size[c]-1 for j in a)
    return frozenset(a)

def triple(*args):
    return tuple(sorted(args))

def layer(t):
    return sum(size[c] for c in t)
@lru_cache(200000)
def covers(t,forward=True):
    out=set()
    for a in set(t):
        other=list(t)
        other.remove(a)
        changes=(next_arm if forward else prev_arm)(a)
        out.update(triple(b,*other) for b in changes if b is not None and size[b]>=3)
    return frozenset(out)
def adj(T,forward=True):
    return set().union(*(covers(t,forward) for t in T))

def fullcheck(m):
    t=m*3+2
    A,B,L=star(m),star(m+1),star(m+2)
    D=up(A)
    diag=triple(D,D,D)
    db=triple(B,B,B)
    good=triple(A,L,L)
    cases=[(triple(A,B,B),169-(m==4)),(triple(A,A,L),187-(m==4))]
    for C in (star(3),up(star(2))):
        cases.append((triple(C,C,star(3*m-4)),176))
        if m%2:
            R=star((3*m-1)//2)
            cases.append((triple(R,R,C),179))
    wins=set()
    seen=False
    summary=[]
    for X,b in cases:
        x1=covers(X)
        x2=adj(x1)
        x3=adj(x2)
        assert layer(X)==t and len(x1)+len(x2)+len(x3)==b
        # include even the additional star, unary and P2 diagonal cases on every row
        candidates=adj(adj(x3,False),False)|{db,diag}
        if m%2==0:
            H=intern(((star(2),m//2),))
            candidates.add((H,)*3)
        candidates-=x1
        part=[]
        for Y in candidates:
            assert layer(Y)==t+1
            y1=covers(Y)
            y2=adj(y1)
            base=b+len(y1-x2)+len(y2-x3)
            old=X==cases[0][0] and Y==diag
            if base>199 and not old:
                continue
            assert base>=194
            blocked=x3|y2
            pred=adj(blocked,False)-x2-y1
            assert all(layer(z)==t+2 for z in pred)
            buckets={}
            for z in pred:
                delta=len(covers(z)-blocked)
                assert delta< len(covers(z))
                buckets.setdefault(delta,set()).add(z)
            d=min(buckets)
            if old:
                assert d==5 and base+d==201-(m==4)
                assert buckets[d]=={triple(A,A,star(m+4)),triple(D,D,L)}
                seen=True
            assert base+d>=199
            if base+d==199:
                assert b==176 and Y==db and buckets[d]=={good}
                assert (len(x1),len(x2|y1),len(blocked)+d)==(6,35,158)
                wins.add(X)
            part.append((base,d,len(pred),len(buckets[d])))
        summary.append((b,len(candidates),tuple(sorted(part))))
    assert wins=={x for x,b in cases if b==176} and seen
    print('m',m,'boundary',summary,flush=True)
    return summary
if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    base=fullcheck(45)
    assert fullcheck(281474976710655)==base
    assert fullcheck(47)==base
    for i in (46,48,281474976710656):
        fullcheck(i)
    for i in range(4,45):
        fullcheck(i)
