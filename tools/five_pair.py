"""Single sides, first-row tie and all upper comparisons. No external code."""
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

def shapes(nmax):
    # All unlabeled rooted trees up to isomorphism, with multiplicity of leaves.
    pool=[leaf]
    bysize={1:[leaf]}
    for n in range(2,nmax+1):
        def forests(cap,min_i,xs):
            yield node(*xs,tips=cap)
            for i in range(min_i,len(pool)):
                t=pool[i]
                if sz(t)>cap:break
                yield from forests(cap-sz(t),i,xs+[t])
        row=list(forests(n-1,1,[]))
        assert len(row)==len(set(row))
        bysize[n]=row
        pool.extend(row)
    return bysize

def trial(b,by):
    E=star(b)
    Z=star(b+1)
    Y=node(path(2),tips=b-3)
    U=unary(E)
    U2=unary(U)
    two=node(E,tips=2)
    one=node(E,tips=1)
    edge=node(E,path(2))
    def top(t):
        return le(E,t) and not le(Y,t)
    def eligible(x):
        w=node(E,x)
        return top(w) and le(edge,w) and not any(le(t,w) for t in (Z,U2,two))
    assert eligible(E)
    least={n:sum(map(eligible,row)) for n,row in by.items() if n>=2}
    assert least[2]==1 and least[3]==2
    for T,R in ((star,path),(path,star)):
        H=node(E,T(3))
        for n,row in by.items():
            if n<3:continue
            kept=[x for x in row if eligible(x) and not le(H,node(E,x))]
            assert kept==([R(n)] if R==path or n<=b else [])
        assert le(H,node(E,E))==(T==star)
    mids=[Y,unary(Y),node(path(2),path(2),tips=b-4),node(path(3),tips=b-3),node(star(3),tips=b-3)]
    assert all(le(Y,t) and not le(E,t) for t in mids)
    pairs=list(combinations_with_replacement(mids,2))
    def forms(T,R):
        labels=(Z,U2,two,node(E,T(3)),node(E,R(4)),node(E,R(3)),edge,one,U,E)
        assert all(top(t) for t in labels)
        assert [sz(t)-b for t in labels]==[1,2,3,4,5,4,3,2,1,0]
        assert not any(le(x,y) for i,x in enumerate(labels) for y in labels[i+1:])
        return [(t,*p) for i,t in enumerate(labels) for p in ([(Y,Y)] if i<5 else pairs)]
    a=forms(star,path)
    c=forms(path,star)
    for x,y in zip(a,c):
        assert sum(map(sz,x))==sum(map(sz,y))
        for z,w in zip(a,c):
            assert mat(x,z)==mat(y,w)
    return len(a)**2

def clocks():
    count=0
    for lens in product(range(1,5),repeat=5):
        t=3*2**48-1
        b=2**48
        time=t+7
        r=2
        for h,n in zip([4,3,2,1,0],lens):
            assert time-(b+h)==2*b+r
            time+=n
            r+=1+n
        assert time==t+r
        assert r-2==5+sum(lens)
        count+=1
    print('sample lengths',count)

if __name__=='__main__':
    by=shapes(11)
    print('pool',sum(map(len,by.values())))
    for b in (7,8,9,10,11,12,2**48):
        print('b',b,trial(b,by))
    clocks()
