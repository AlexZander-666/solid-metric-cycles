"""Independent small checks of distances and the candidate returned by basis.py."""
from pathlib import Path
import runpy
from math import inf
basis=runpy.run_path(str(Path(__file__).with_name('basis.py')))['basis']
if not __debug__:raise RuntimeError('Assertions are required')
def check(w):
    n=len(w)
    V=range(n)
    arcs=set()
    for i,c in enumerate(w):
        j=(i+1)%n
        if c!='-':arcs.add((i,j))
        if c!='+':arcs.add((j,i))
    D=[]
    for s in V:
        ds=[inf]*n
        ds[s]=0
        for _ in range(n-1):
            for x,y in arcs:ds[y]=min(ds[y],ds[x]+1)
        D.append(ds)
    def test(S):
        return all(any(D[s][v]!=min(D[s][x] for x in V if X>>x&1) for s in S)
                   for v in V for X in range(1,1<<n) if X!=1<<v)
    b=basis(w)
    assert test(b['S'])
    assert len(set(b['S']))==b['beta']==min(i.bit_count() for i in range(1,1<<n)
          if test([x for x in V if i>>x&1]))
    last=0
    for item in b['packing']:
        u,v=item['pair']
        left,right=item['interval']
        assert last<left<=right<n
        assert {s for s in V if D[s][u]<D[s][v]}=={(b['p']+x)%n for x in range(left,right+1)}
        last=right
    assert b['beta']==len(b['packing'])+1
    if w=='++-':
        S=[0,1]
        assert not test(S) and all(any(D[s][u]<=D[s][v] for s in S) for u in V for v in V if u!=v)
    print(w,b)
for w in ('+++','++-','+-+-','****','*****','******','*+-***','-***+*-'):check(w)
