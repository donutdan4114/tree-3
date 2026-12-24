# Independent finite checks for the second cuts, 24 December 2026 UTC.
# Each tree is represented by its integer index in an interned table.
from functools import lru_cache
from sys import argv
from itertools import product, combinations_with_replacement
from collections import Counter
shape = []
size = []
table = {}
def node(*ch):
    ch = tuple(sorted(ch))
    if ch not in table:
        table[ch] = len(shape)
        size.append(1 + sum(size[i] for i in ch))
        shape.append(ch)
    return table[ch]
tip = node()
def U(v,j=1):
    for _ in range(j):
        v = node(v)
    return v
def star(d):
    return node(*([tip]*d))
@lru_cache(None)
def emb(x,y):
    if x == tip or x == y:
        return True
    if size[x] >= size[y]:
        return False
    A,B = shape[x],shape[y]
    if len(A)<=len(B):
        # Leaves can take arbitrary remaining slots. Seek a matching
        # of all nonleaf source children using augmenting paths.
        taken = {}
        def place(i, checked):
            for j,child in enumerate(B):
                if j in checked or not emb(A[i], child):
                    continue
                checked.add(j)
                if j not in taken or place(taken[j], checked):
                    taken[j] = i
                    return True
            return False
        if all(place(i,set()) for i,child in enumerate(A) if child!=tip):
            return True
    return any(emb(x,child) for child in set(B))
def pair(a,b):
    x,y=a
    t,v=b
    return (emb(x,t) and emb(y,v)) or (emb(x,v) and emb(y,t))
def cost(a):
    return sum(size[x] for x in a)
def count(m):
    d=m-1
    A,E,Z=star(d),star(d+1),star(d+2)
    Y=node(U(tip),*([tip]*(d-1)))
    P=node(U(tip),U(tip),*([tip]*(d-2)))
    Yp=node(U(tip,2),*([tip]*(d-1)))
    Yf=node(star(2),*([tip]*(d-1)))
    @lru_cache(None)
    def code(w):
        if w==tip:
            return star(d-1)
        r=len(shape[w])
        if r>=d:
            assert all(x==tip for x in shape[w])
            return node(U(tip,r-d+1),*([tip]*(d-1)))
        return node(*map(code,shape[w]))
    W=(E,Z,star(d+5),U(E),U(E,3),node(E,tip),node(A,E),node(Z,A,E),node(E,tip,U(tip)),node(star(d-1),U(E)))
    M=(Y,P,Yp,Yf,U(Y),U(P),U(Y,2),node(tip,Y),node(Y,Y),node(Yp,Yf),node(Y,P),node(A,P,Y),node(tip,U(Y)))
    ok=lambda v: emb(Y,v) and not emb(E,v)
    for w in W:
        assert emb(E,w) and not emb(Y,w)
        assert not emb(E,code(w)) and not emb(P,code(w)) and size[code(w)]<=d*size[w]
    for v in M:
        assert ok(v)
    for w,z in product(W,repeat=2):
        assert not emb(code(w),code(z)) or emb(w,z)
    ct=Counter()
    for c,h in [(Y,Y),(Y,P),(P,P),(P,Yp),(U(Y),Yf),(Yf,U(P)),(Yp,node(Y,Y)),(U(P),node(tip,U(Y)))]:
        assert size[c]<=size[h]
        g=node(c,P)
        gp=node(h,P)
        r=U(g,3)
        b=m+1
        s=max(3*m+4,b+size[c]+size[h])
        assert all(ok(v) for v in (g,gp,r))
        # Allow the completely free arm to carry the entire guard tree.
        # Enumerate both orientations and both cases whenever permitted.
        terms=[]
        for t,v in product(M, M+(g,r,U(r),U(r,3),node(r,r))):
            if pair((c,h),(t,v)):
                continue
            cases=[]
            if not emb(c,t): cases.append(1)
            if not emb(h,t) and not emb(h,v): cases.append(2)
            if not cases: assert not emb(c,v)
            for case in cases:
                for w in W:
                    if case==1:
                        a=node(g,code(w),node(g,t))
                        z=node(r,v)
                        assert not emb(r,a) and size[a]>size[r]
                    else:
                        a=r
                        z=node(r,node(gp,code(w),node(gp,t,v)))
                    assert ok(a) and ok(z)
                    assert b+size[a]+size[z]+d-1<=d*cost((w,t,v))+4*s
                    # Maximum possible padding in the target is hardest.
                    left=(a,z)
                    right=(a,U(z,d-1))
                    assert not pair((U(r),U(r)),right)
                    ct['fillers']+=1
                    # Keep all ten upper inputs for price and filler checks.
                    # Use two for pairwise comparisons unless explicitly expanded.
                    if "--all-uppers" in argv or w in W[::5]:
                        terms.append((case,w,t,v,left,right))
        emb.cache_clear()
        for row,(ca,w,t,v,l,_) in enumerate(terms):
            if row % 256 == 0 and emb.cache_info().currsize > 1000000:
                emb.cache_clear()
            for cb,ww,tt,vv,_,rgt in terms:
                if ca!=cb: ct['cross']+=1
                if pair(l,rgt):
                    assert ca==cb and emb(w,ww) and pair((t,v),(tt,vv))
                    ct['hit']+=1
        ct['ordered']+=len(terms)**2
        emb.cache_clear()
    for D in M:
        b=m+1
        u=max(4*b+5,b+size[D])
        j=2*b+4
        assert b+size[D]+j<=2*u-2*b-1
        assert 2*u-2*b-1+j-1==2*u+2
        terms=[]
        for t,v in combinations_with_replacement(M,2):
            if emb(D,t) or emb(D,v):
                continue
            z=(Y,node(D,t,v))
            assert ok(z[1]) and not pair((Y,U(D,2)),z)
            assert cost(z)==b+1+size[D]+cost((t,v))
            terms.append(((t,v),z))
        for (tv,z),(others,rgt) in product(terms,repeat=2):
            assert not pair(z,rgt) or pair(tv,others)
        ct['pair-ordered']+=len(terms)**2
        ct['pair-fillers']+=len(terms)
    return ct
total=Counter()
for m in (5,8,12,20):
    ct=count(m)
    print(m,ct)
    total+=ct
print('total',total)
assert total['ordered']==(186366000 if '--all-uppers' in argv else 7454640)
assert (total['fillers'],total['pair-ordered'],total['pair-fillers'])==(69160,174540,2724)
m=2**48-1;d=m-1;t=3*m+2
for s in (2*t,2*t+1,2**80,2**600,2**1200):
    L=s-5*m-17
    assert 8*(L-105)>=s
    budget=L
    for i in reversed(range(55)):
        budget+=budget-2*i+1
    assert budget-L==2**55*(L-105)-L-5>=2**50*s>=d*(s+1)+4*s
print('sorted rows and fees OK')
