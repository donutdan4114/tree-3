"""Independent checks for FiveUpper.md. No repository imports."""
from functools import cache
from itertools import combinations_with_replacement,product
from collections import Counter

def root(*args): return tuple(sorted(args))
leaf=()
def up(T,k=1):
    for _ in range(k): T=(T,)
    return T
def star(d): return (leaf,)*d
@cache
def size(T): return 1+sum(map(size,T))
@cache
def match(P,T):
    if not P: return True
    if len(P)>len(T): return False
    x=P[-1]
    return any(emb(x,y) and match(P[:-1],T[:j]+T[j+1:])
               for j,y in enumerate(T) if not j or y!=T[j-1])
@cache
def emb(P,T):
    if P==T: return True
    if size(P)>=size(T): return False
    return match(P,T) or any(emb(P,y) for y in set(T))
@cache
def trees(n):
    if n==1:return (leaf,)
    out=set()
    def visit(rem,p):
        if not rem:
            out.add(p)
            return
        for k in range(1,rem+1):
            for c in trees(k):
                if p and c<p[-1]: continue
                visit(rem-k,p+(c,))
    visit(n-1,())
    return tuple(sorted(out))
def through(n):return tuple(x for k in range(1,n+1) for x in trees(k))
def sample(d):
    m=d+1;b=m+1
    A=star(d);E=star(d+1);Z=star(d+2)
    Y=root(up(leaf),*star(d-1))
    M=lambda x:emb(Y,x) and not emb(E,x)
    W=lambda x:emb(E,x) and not emb(Y,x) and not emb(Z,x) and size(x)>b
    T=through(b+3)
    middle=[x for x in T if M(x)]
    U=[x for x in T if W(x)]
    assert all(emb(up(E),x) for x in U)
    assert {x for x in U if size(x)<=b+2}=={up(E),up(E,2),root(E,leaf)}
    assert all((not emb(root(E,leaf),x))==(x==up(E,size(x)-b)) for x in U)
    covers={x for x in middle if size(x)==b+1}
    assert covers=={up(Y),root(up(leaf),up(leaf),*star(d-2)),
                    root(up(leaf,2),*star(d-1)),root(star(2),*star(d-1))}
    pool=[T for T in middle if size(T)<=b+1]
    pairs=list(combinations_with_replacement(pool,2))
    totals=Counter()
    def check(items,kind):
        for _,_,p in items:
            assert all(M(x) for x in p)
        for (i,x,p),(j,y,q) in product(items,repeat=2):
            assert not match(p,q) or (i<=j and match(x,y))
            totals[kind]+=1
    for C,D in pairs:
        if size(C)>size(D): C,D=D,C
        R=root(C,leaf,leaf)
        items=[]
        for i,(T,V) in product(range(3),pairs):
            if match(root(C,D),root(T,V)):continue
            if emb(C,T): T,V=V,T
            if not emb(C,T):
                H=root(up(C,i),T)
                assert not emb(R,H) and size(H)>size(R)
                q=root(H,root(R,V))
            else:
                assert not emb(D,T) and not emb(D,V)
                q=root(R,root(R,root(up(D,i),T,V)))
            assert not match(root(up(R),up(R)),q)
            items.append((i,root(T,V),q))
        check(items,'pair')
    for C in covers:
        small=[x for x in middle if size(x)<=b+2 and not emb(C,x)]
        items=[]
        for i,T in product(range(3),small):
            q=root(up(C,i),T)
            assert not emb(root(C,leaf,leaf),q)
            items.append((i,(T,),(q,)))
        check(items,'single')
        small=[x for x in small if size(x)<=b+1]
        items=[]
        for i,(T,V) in product(range(3),combinations_with_replacement(small,2)):
            if C==up(Y):
                q=root(up(T,i),V)
                assert not match(root(root(Y,leaf),Y),q)
            else:
                q=root(root(up(C,i),T,V),Y)
                assert not any(match(root(X,Y),q) for X in middle if size(X)>size(C) and emb(C,X) and len(X)==d)
            items.append((i,root(T,V),q))
        check(items,'first')
    for k in range(4):
        start=up(E,1+k)
        assert W(start)
    print(d, len(U),len(middle),totals)
# Exact weak game from size three. Every optimal first move can be taken full.
# The two size-three stars and paths have chain residuals (Lemma in text).
def bounded_weak():
    for T in through(8):
        if not emb(star(2),T): assert T==up(leaf,size(T)-1)
        if not emb(up(leaf,2),T): assert T==star(size(T)-1)

# All strict W through the first nine possible turns.  With d>=7 one E
# replaces a tip in a tree of size <=10. Two E's would need >=2*b+1.
@cache
def tipped(X,E):
    if X==():return {E}
    return {root(*X[:i],Q,*X[i+1:]) for i,x in enumerate(X)
                for Q in tipped(x,E)}
def strict(d):
    b=d+2
    E=star(d+1);Y=root(up(leaf),*star(d-1));Z=star(d+2)
    stricts={W for x in through(10) for W in tipped(x,E)
         if size(W)>b and not emb(Y,W) and not emb(Z,W)}
    assert max(map(size,stricts))<=b+9
    assert all(emb(E,W) for W in stricts)
    U=up(E); A=up(U); B=root(E,leaf,leaf)
    H=root(E,leaf);I=root(E,up(leaf))
    P=up(leaf,2);S=star(2)
    aff=lambda n:{w for w in stricts if size(w)<=b+n}
    live=lambda x:{w for w in stricts if not any(emb(p,w) for p in x)}
    assert aff(2)=={A,H,U}
    assert live([H])=={up(E,n) for n in range(1,10)}
    assert aff(3)&live([A])=={B,I,H,U}
    assert live([A,I])=={root(E,*star(n)) for n in range(min(8,d-2)+1)}
    assert aff(4)&live([A,B])=={root(E,S),root(E,P),I,H,U}
    assert live([A,B,root(E,S)])=={U}|{root(E,up(leaf,n-1)) for n in range(1,9)}
    assert live([A,B,root(E,P)])=={U}|{root(E,star(n-1)) for n in range(1,9)}
    best=[]
    def traverse(pre):
        assert len(pre)<9
        options=aff(2+len(pre))&live(pre)
        if not options: best.append(pre)
        for W in options: traverse(pre+(W,))
    traverse(())
    opt=max(map(len,best))
    win={xs for xs in best if len(xs)==opt}
    assert opt==8 and win=={(A,B,root(E,S),root(E,up(leaf,3)),root(E,P),I,H,U),
                (A,B,root(E,P),root(E,star(3)),root(E,S),I,H,U)}
    print('strict',d,len(stricts),'maximal',len(best),'opt',opt,'winners',len(win))
def finite_checks():
    bounded_weak()
    for d in (4,5,6): sample(d)
    for d in (7,8,9): strict(d)
if __name__=='__main__': finite_checks()
