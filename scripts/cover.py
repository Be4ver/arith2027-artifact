"""Proof-producing rational covers of [1,2] for small channel precisions.
The generator uses integer square roots, the checker only integer inequalities.
"""
from pathlib import Path
from bisect import bisect_right
from math import isqrt
from fractions import Fraction as F
import csv,hashlib
UNIT=1<<40
BASE=Path(__file__).resolve().parents[1]

def params(t):
    m=2**(t-1)
    n=isqrt(25*(1<<t)//9)
    s=6*n+3
    assert 9*n*n<=25*(1<<t)<9*(n+1)**2
    grid=[j<<k for k in range(6) for j in range(m,2*m)]+[64*m]
    return m,s,grid

def limit(t,numerator=2,denominator=1):
    return isqrt((UNIT*numerator)**2//((1<<(3*t))*denominator**2))

def greedy(t,eps,s_override=None):
    # P = i/m, Q = j/(8m), shape = s/8. Candidate centres use weight 3/4 on Q.
    m,s,grid=params(t)
    if s_override:s=s_override
    J=128*m*m*(s+8)
    U=UNIT
    X=U
    while X<2*U:
        best=(X,0,0)
        i0=X*m//U
        for i in [i0,i0+1]:
            start=128*s*i*i
            maxsq=((U+eps)*X**2*J//U**3-start)//9
            if maxsq<0:continue
            last=bisect_right(grid,isqrt(maxsq))
            for j in reversed(grid[max(0,last-4):last]):
                # F(x) = max(G - x^2, G - 4Dx + 3x^2) <= eps*x^2.
                # D=(4*s*i+3*j)/(4*m*(s+8)), G=(128*s*i^2+9*j^2)/J.
                A=(3*U-eps)*J
                B=128*m*(4*s*i+3*j)*U**2
                C=(start+9*j*j)*U**3
                if A*X*X-B*X+C>0:continue
                end=(B+isqrt(B*B-4*A*C))//(2*A)
                end=min(end,(i0+1)*U//m)
                best=max(best,(end,i,j))
        Y,i,j=best
        if Y<=X:raise ValueError((t,X/U,s,eps/U))
        yield X,Y,i,j
        X=Y

def verify(t,eps,cover,s_override=None):
    m,s,grid=params(t)
    if s_override:s=s_override
    words=set(grid)
    prev=UNIT;count=0;qmin=1<<120;qmax=0
    fp=hashlib.sha256()
    I=128*m*m*(s+8)
    for X,Y,i,j in cover:
        assert X==prev and X<Y<=2*UNIT and m<=i<=2*m and j in words
        assert (i-1)*UNIT<=X*m and Y*m<=(i+1)*UNIT
        for v in (X,Y):
            # Both branches of 2 x |D-x| + (D-x)^2 + s/8 (P-D)^2.
            d=4*s*i+3*j
            W=d*UNIT-v*4*m*(s+8)
            V=i*4*(s+8)-d
            R=4*m*(s+8)
            assert (16*v*abs(W)*R+8*W*W+s*V**2*UNIT**2)*UNIT <=8*eps*v**2*R**2
        prev=Y
        qmin=min(qmin,j);qmax=max(qmax,j)
        fp.update(f'{X},{Y},{i},{j}\n'.encode('ascii'))
        count+=1
    assert prev==2*UNIT
    return dict(t=t,shape=str(F(s,8)),eps_ticks=eps,cells=count,minQ=str(F(qmin,8*m)),
                maxQ=str(F(qmax,8*m)),sha256=fp.hexdigest())
def main(out=BASE):
    rows=[]
    (out/'analysis').mkdir(exist_ok=True,parents=True)
    folder=out/'certificates/covers'
    folder.mkdir(parents=True,exist_ok=True)
    for t in range(3,11):
        eps=limit(t)
        steps=list(greedy(t,eps))
        row=verify(t,eps,steps)
        with (folder/f't{t}.csv').open('w',newline='') as fp:
            w=csv.writer(fp,lineterminator='\n')
            w.writerow(['left','right','i','j'])
            w.writerows(steps)
        rows.append(row)
        print(row,flush=True)
    with (out/'analysis/covers.csv').open('w',newline='') as fp:
        w=csv.DictWriter(fp,fieldnames=rows[0],lineterminator='\n')
        w.writeheader();w.writerows(rows)
if __name__=='__main__':
    import sys
    main(Path(sys.argv[1]) if len(sys.argv)>1 else BASE)
