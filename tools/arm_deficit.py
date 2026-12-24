# Finite stress tests of the two small corollaries. No project imports.
from functools import lru_cache
L = ()
def tree(children):
    return tuple(sorted(children))
def unary(T):
    return (T,)
def star(n):
    return (L,) * (n-1)

# Enlarge a tree by adding one leaf, without using the embedding test.
@lru_cache(None)
def grow(T):
    out = {tree(T+(L,))}
    for i,S in enumerate(T):
        out.update(tree(T[:i]+(U,)+T[i+1:]) for U in grow(S))
    return out

# Generate distinct predecessors by removing a leaf or suppressing a unary vertex.
# Every vertex outside a meet-closed image can be removed by such a sequence.
@lru_cache(None)
def drop(T):
    out = set()
    if len(T)==1:
        out.add(T[0])
    for i,S in enumerate(T):
        if not S:
            out.add(T[:i]+T[i+1:])
        else:
            out.update(tree(T[:i]+(U,)+T[i+1:]) for U in drop(S))
    return out

@lru_cache(None)
def down(T):
    out = {T}
    for S in drop(T):
        out.update(down(S))
    return out

pool = {L}
P = L
ordinary = {P}
strict = [0]*10
total = defect = 0
for n in range(1,14):
    if n>1:
        pool = set().union(*(grow(T) for T in pool))
        P = unary(P)
        ordinary.update((P,star(n)))
    deficit = []
    for T in pool:
        D = down(T)
        total += 1
        if T not in ordinary:
            assert len(D)>=2*n-4
        # One-step predecessors of size n-1 suffice to test defect >=2.
        if T not in ordinary and not (drop(T) & ordinary):
            defect += 1
            deficit.append(3*n-len(D))
            assert len(D)>=3*n-18
        for m in range(5,10):
            E,Z = star(m+1),star(m+2)
            Y = tree((L,)*(m-2)+(unary(L),))
            if n>m+1 and E in D and Y not in D and Z not in D:
                strict[m]+=1
                assert unary(E) in D
    print(n,len(pool),len(deficit),max(deficit,default=None))
print("total",total,"defect >= 2",defect,"strict",strict[5:])
cases = 0
for c in range(2,101):
    for f in range(c+1):
        a=c
        bound=sum((min(i,f)+1)*(a-i+1) for i in range(c+1))
        assert bound>=3*(a+c+f)-11
        cases+=1
print("minimum leading excess",cases)
# Basic role checks for the optional graft construction.
small = [L]
allS = []
for n in range(1,8):
    if n>1: small=set().union(*(grow(T) for T in small))
    if n>=2: allS.extend(T for T in small if star(4) not in down(T))
cross=0
for m in (5,8):
    k=m-2
    E=star(m+1)
    def G(T): return tree((L,)*k+(T,))
    Y=G(unary(L))
    stems=[Y]
    for i in range(4): stems.append(unary(stems[-1]))
    for T in allS:
        D=down(G(T))
        assert Y in D and E not in D and all(Z not in D for Z in stems[1:])
        for V in allS:
            assert G(V) not in D or V in down(T)
            cross+=1
print("payloads",len(allS),"graft comparisons",cross)
