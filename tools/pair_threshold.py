# Independent one-step and role checks for the sharp pair threshold, 24 Dec 2026.
# Explicit small children, with a count for immediate leaf children.
from functools import cache
from itertools import combinations_with_replacement, product
L=(0,())
def rt(n,*K):
    return (n+K.count(L),tuple(sorted(x for x in K if x!=L)))
def U(T): return rt(0,T)
@cache
def n(T): return 1+T[0]+sum(map(n,T[1]))
@cache
def grow(T):
    r,K=T
    out={rt(r+1,*K), U(T)}
    if r: out.add(rt(r-1,*K,U(L)))
    for i,X in enumerate(K):
        out.update(rt(r,*(K[:i]+K[i+1:]),Y) for Y in grow(X))
    return out
@cache
def e(S,T):
    if S==T or S==L: return True
    if n(S)>=n(T): return False
    r,H=S; p,K=T
    def match(i,rest):
        if i==len(H): return True
        return any(e(H[i],X) and match(i+1,rest[:j]+rest[j+1:]) for j,X in enumerate(rest))
    if r+len(H)<=p+len(K) and match(0,K): return True
    return any(e(S,X) for X in K)
def pair(P,Q):
    a,b=P
    c,d=Q
    return e(a,c) and e(b,d) or e(a,d) and e(b,c)
def cost(P): return sum(map(n,P))
P2=U(L)
P3=U(P2)
S3=rt(2)
S={P2}
small=set()
for _ in range(3,8):
    S=set().union(*(grow(T) for T in S))
    small.update(S)
assert len(small)==83
for b in (9,12,17,2**48):
    k=b-3
    G=lambda V:rt(k,V)
    E=rt(b-1)
    Y=G(P2)
    a,f,d=G(P3),G(S3),U(Y)
    h=rt(k-1,P2,P2)
    mid=lambda X:e(Y,X) and not e(E,X)
    strict=lambda X:mid(X) and n(X)>b
    F={X for X in grow(Y) if mid(X)}
    assert F=={a,f,d,h} and len(F)==4
    assert all(n(X)==b+1 for X in F)
    for D in F:
        C=F-{D}
        allowed=[P for P in combinations_with_replacement(F,2) if not pair((Y,D),P)]
        assert len(allowed)==6 and all(cost(P)==2*b+2 and set(P)<=C for P in allowed)
        assert all(P==Q or not pair(P,Q) for P in allowed for Q in allowed)
    six=[rt(6)]+[rt(4,X) for X in (S3,U(P3),P3,P2,L)]
    pref3=[(a,a),(U(a),f),(a,f),(f,f)]
    pref4=[(d,d),(d,h),(h,h),(d,a)]
    # The original four-cover variant leaves f as the fixed arm.
    for prefix,mark in ((pref3,d),(pref4,f)):
        line=prefix+[(mark,G(V)) for V in six]
        for i,P in enumerate(line):
            assert all(strict(X) for X in P) and cost(P)<=2*b+2+i
            assert all(not pair(Q,P) for Q in line[:i])
        for V in small:
            assert strict(G(V)) and n(G(V))==b-2+n(V)
            assert all(not pair(Q,(mark,G(V))) for Q in prefix)
        for T,V in product(small,repeat=2):
            assert pair((mark,G(T)),(mark,G(V)))==e(T,V)
    v=2*b+2; u=4*b+4
    assert 2*u+2-v==6*b+8<10*b
    assert u-v+1==2*b+3<10*b
    u+=1
    assert u+2*b+4==2*u-2*b-1
    assert 2*u-2*b-1+2*b+3==2*u+2
    print(b,'4 covers, 6 compulsory strict pairs per preceding cover, both warmups OK')
print('ordered payload checks',4*2*83**2)
