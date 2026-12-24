"""Check the small rows of Shadow.md by pruning. Run with assertions enabled."""

from two_moves import layer,extensions
for t in [13,14,16,17]:
    a,b,c=(layer(3,t-9+d) for d in range(3))
    e=extensions(a,b); f=extensions(b,c)
    k,j=divmod(t,3);B=((),)*k;A=((),)*(k-1)
    guess=tuple(sorted([A]*(3-j)+[B]*j)); win=a.index(guess)
    s0=q0=100000; short=0; nt=0
    for i,g in enumerate(e):
        F=set().union(*(f[y] for y in g)); h=len(F)
        s0=min(s0,h)
        if h>35:continue
        short+=1
        assert (h==30)==(win==i)
        for y,H in enumerate(f):
            if y in g:continue
            q=h+len(H-F)
            q0=min(q0,q)
            if q<=36-j:
                assert i==win and q==36-j
                nt+=1
    assert (s0, q0, nt) == (30, 36-j, 2 if t == 14 else 1)
    print(t,len(a), len(b),len(c),s0,q0,short,nt,flush=True)
