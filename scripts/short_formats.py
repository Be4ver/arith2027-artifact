"""An exact, finite interval test for the remaining channel precisions 3 through 7.
All inequalities, comparisons and interval merges use Python integers. No
device support or precomputed floating-point tables are needed.
"""
from fractions import Fraction as F
from math import isqrt
from bisect import bisect_left,bisect_right
from pathlib import Path
from itertools import product
import csv

N=4096
H=10**7

def ceil_sqrt(x):
    m=isqrt(x.numerator//x.denominator)
    return m+int(m*m<x)

def ceil(x):
    return -(-x.numerator//x.denominator)

def tolerance(t):
    T2=F(1,2**(3*t))
    hi=F(ceil_sqrt(H*H*F(127,250)**2*T2),H)
    T=F(ceil_sqrt(10**24*T2),10**12)
    eps=T/2
    delta=T/128
    assert eps+delta+eps*delta<=hi and eps*(1+delta)**2<=hi<F(1,2**t+1)
    return int(hi*H)

def meet(old,new):
    # Old intervals are disjoint and sorted. New intervals may overlap.
    ans=[]
    for a,b in old:
        for x,y in new:
            if b<x:continue
            if y<a:continue
            ans.append((max(x,a),min(b,y)))
    ans.sort()
    merged=[]
    for a,b in ans:
        if merged and a<=merged[-1][1]:
            if b>merged[-1][1]:merged[-1]=(merged[-1][0],b)
        else:merged.append((a,b))
    return merged

def hits(grid,z,p):
    return grid[bisect_left(grid,(z*(H-p)+H-1)//H):bisect_right(grid,z*(H+p)//H)]

def prune(old,P,Q,z,b,lower=None,upper=None):
    trial=[]
    for p in P:
        a=(z-p)*H-z*b;d=H
        c=(z-p)*H+z*b;e=H
        if upper is not None and a*upper<p*(H-upper)*H:a,d=p*(H-upper),upper
        if lower is not None and c*lower>p*(H-lower)*H:c,e=p*(H-lower),lower
        if a*e>c*d:continue
        for q in Q:
            if q==p:
                if a<=0<=c:return old
                continue
            if q>p:lo,l,hi,h=a,d*(q-p),c,e*(q-p)
            else:lo,l,hi,h=-c,e*(p-q),-a,d*(p-q)
            if old is not None and not any(
                lo*r.denominator<=l*r.numerator and h*m.numerator<=hi*m.denominator
                for m,r in old):continue
            trial.append((F(lo,l),F(hi,h)))
    if old is None:
        if not trial:return []
        old=[(min(x for x,y in trial),max(y for x,y in trial))]
    return meet(old,trial)

def phase_set(m):
    return sorted({F(i if i>=j else 2*i,j) for i,j in product(range(m,2*m),repeat=2)})

def test(t,limit=None):
    parts=32;sub=16;max_steps=N
    m=2**(t-1)
    assert N%(m*16)==0
    b=tolerance(t)
    low=F(0)
    phases=phase_set(m)
    grid=sorted(n*(N//(16*m))*(1<<k) for n in range(m,2*m) for k in range(6))
    # Include the midpoint first. Subsequent points permute the grid.
    probes=[N//(2*m)]+[i*1597%N for i in range(max_steps)]
    maxcount=0;maxstates=0;sizes=0
    slices=[]
    tol=F(b,H)
    maxq=0
    for i in range(parts):
        x=low+(1-low)*i/parts
        y=low+(1-low)*(i+1)/parts
        radius=F(ceil_sqrt(4*H**2*tol*y),H)*(1+tol)/(1-tol)**2
        for k in range(sub):
            pl=(1-tol)*(1-radius*(k+1)/sub)
            ph=(1+tol)*(1+radius*(sub-k)/sub)
            if ph < pl*(1+F(1,m)):continue
            assert x>0
            qr=b+ceil_sqrt(4*H**2*tol/x)
            maxq=max(maxq,qr)
            assert qr*8<7*H and F(1,8)<pl<=ph<2
            slices.append((16*i+k,x,y,int(pl*H),ceil(ph*H),qr,int((1-radius*(k+1)/sub)*H),ceil((1+radius*(sub-k)/sub)*H)))
    source=Path(__file__).resolve().parents[1]/'certificates/lower'/f't{t}.csv'
    with source.open('r',encoding='ascii',newline='') as fp:
        rows=csv.reader(fp)
        assert next(rows)==['gamma']+[f'b{i}' for i in range(512)]
        saved={F(row[0]):list(map(int,row[1:])) for row in rows}
    assert sorted(saved)==phases
    for index,gamma in enumerate(phases[:limit]):
        if index%250==0:print(t,index,len(phases),sizes,flush=True)
        P=[x*gamma.denominator for x in grid]
        Q=[x*gamma.numerator for x in grid]
        recorded=saved[gamma]
        assert [k for k,r in enumerate(recorded) if r]==[row[0] for row in slices]
        for slot,low,up,pl,ph,qr,lower,upper in slices:
            cand=None
            for count,j in enumerate(probes,1):
                z=(N+j)*gamma.denominator
                cand=prune(cand,P[bisect_left(P,(pl*z+H-1)//H):bisect_right(P,ph*z//H)],hits(Q,z,qr),z,b,lower,upper)
                if count==1 and cand:
                    cand=meet(cand,[(-up/(1-up) if up!=1 else min(cand[0][0],-low/(1-low)),-low/(1-low)),(low/(1+low),up/(1+up))])
                assert cand is not None
                maxstates=max(maxstates,len(cand))
                if not cand:break
            assert not cand,(t,gamma,slot,cand)
            assert count<=recorded[slot],(t,gamma,slot,count,recorded[slot])
            sizes+=count
            maxcount=max(maxcount,count)
    print('Verified',t,len(phases[:limit]),'phases,',len(slices),'active boxes per phase,',
          sizes,'probes, max',maxcount,'max intervals',maxstates,flush=True)

if __name__=='__main__':
    import argparse
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--precision',nargs='+',type=int,choices=range(3,8),default=list(range(3,8)))
    parser.add_argument('--phase-limit',type=int,default=None)
    args=parser.parse_args()
    for t in args.precision:test(t,args.phase_limit)
