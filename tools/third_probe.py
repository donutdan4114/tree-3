"""Check three double lifts of a largest arm by independent pruning."""
from itertools import combinations
from two_moves import prune, shapes

def size(T):
    return 1 + sum(map(size,T))

def up(T,k=1):
    for _ in range(k):
        T=(T,)
    return T

def leaves(T):
    return ((),())+T

def lift_smallest(T):
    B, *rest = sorted(T,key=size)
    return tuple(sorted([up(B,2)]+rest))

def third(T):
    a=0
    H=T
    while len(H)==1:
        H,=H
        a+=1
    if not H:
        return up(((),(),()),a-1)
    if not a:
        return lift_smallest(T)
    if a==1 and len(H)==2:
        A,B=sorted(H,key=size)
        j=2 if size(A)==1 else 1
        return up(tuple(sorted([up(A,j),up(B,2-j)])))
    return up(leaves(H),a)

def large_preds(T):
    return {T} | prune(T) | {S for P in prune(T) for S in prune(P)}

def check(n):
    cases=[0]*4
    for T in shapes(n):
        probes=[up(T,2),leaves(T),third(T)]
        cases[0 if len(T)>1 else 1 if len(T[0])==2 else 2 if len(T[0])==1 else 3]+=1
        assert all(size(P)==n+2 for P in probes)
        for first,second in combinations(map(large_preds,probes),2):
            assert first & second == {T}, (T,first&second)
    print(n,len(shapes(n)),*cases)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print('size total branch unary-binary longer-stem other-unary')
    for n in range(6,14):
        check(n)
