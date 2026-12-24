"""Boundary checks for Three at cap t+3.
Run from repository root with python3 -B tools/lookahead.py
The argument justifying this finite reduction is in Lookahead.md.
"""
from cross import star, triple, bal, ext, spread, prev, dn, losses


def boundary_cases(m):
    S=star
    A,B=S(m),S(m+1)
    winner_Y=(B,)*3
    winner_Z=triple(A,S(m+2),S(m+2))
    B0,Y0=bal(m)
    yield B0,set(),set(),Y0
    yield triple(A,A,S(m+2)),set(),set(),None
    for C in (S(3),(S(2),)):
        yield triple(C,C,S(3*m-4)),{winner_Y},{(winner_Y,winner_Z)},None
        if m%2:
            R=S((3*m-1)//2)
            yield triple(C,R,R),{winner_Y},set(),None

def check_boundary(m,verbose):
    for X,extras,want,old in boundary_cases(m):
        E=ext(X)
        F=spread(E)
        G=spread(F)
        b=sum(map(len,(E,F,G)))
        winners=set()
        # Each Y whose grandchild intersects G is among the grandparents.
        Ys=(extras|spread(spread(G,prev),prev))-E
        if old:assert old in Ys
        partial=[]
        for Y in Ys:
            H2=F|ext(Y)
            H3=G|spread(ext(Y))
            base=len(E)+len(H2)+len(H3)
            if base>199 and Y!=old:continue
            # Outside the parents, all covers are live, hence >= 6.
            assert base+6>199
            Zs=spread(H3,prev)-H2
            scores=[(base+len(ext(Z)-H3),Z) for Z in Zs]
            assert all(s>=199 for s,z in scores)
            winners.update((Y,z) for s,z in scores if s==199)
            delta=min(s-base for s,z in scores)
            assert delta<6
            if Y==old:
                A,B=star(m),star(m+1)
                assert (b,len(H2),len(H3),delta)==(169-(m==4),34,156-(m==4),5)
                assert {z for s,z in scores if s==base+5}=={
                    triple(A,A,star(m+4)),triple((A,),(A,),star(m+2))}
            partial.append((dn(Y),base,delta))
        assert winners==want
        for Y,Z in winners:
            assert losses(X,Y,Z)==(6,35,158)
        if verbose:print(m,dn(X),b,len(Ys),sorted(partial),len(winners),flush=True)


if __name__ == '__main__':
    import sys
    for m in range(4,46):
        check_boundary(m, m in (4,5,6,45) or '--verbose' in sys.argv)
    print('All boundary checks passed.')
