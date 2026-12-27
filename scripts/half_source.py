"""The discrete binary16 input band with BF16 channels.
This is a separate result. It does not use the continuum fill hypothesis.
"""
from short_formats import F, H, ceil, hits, prune, meet
from pathlib import Path
import json, csv
ROOT=Path(__file__).resolve().parents[1]

def radii():
    e=F(1,32768);p=F(112,10000);q=F(205,10000)
    assert (p*(1-e)-2*e)**2>=4*e and p*(1-e)>2*e
    L=F(1016,1000);U=F(105,100);step=U/1024
    assert (1-p)*L>1 and (1+p)*U<2 and (1-p)*(U-step)>(1+p)*(L+step)
    jump=F(6,1000)
    assert 2*L*(1-e)/256-U*(1+p)*(step+2*e*U)>jump*U*U
    rho=jump**2/(4*e)
    assert 2*e+4*e/jump<q*(1-e)
    return ceil(2*e/(1-e)*H),ceil(p*H),ceil(q*H),rho

def obstruction():
    b,p,q,rho=radii()
    grid=[n<<k for k in range(4) for n in range(128,256)]
    count=0;maximum=0;hist={};first=0
    for i in range(128,256):
        z=round(F(1024*257,i)) if i>128 else 1028
        assert 1024<=z<=2048 and all(abs(F(v*512,i*z)-1)>F(b,H) for v in grid)
        # Process the anchor-dependent test first, then low and interleaved points.
        tests=list(dict.fromkeys([z]+list(range(1025,1041))+[1024+(673*j%1025) for j in range(1025)]))
        assert len(tests)==1025
        for j in range(128,256):
            P=[v*512*j for v in grid]
            Q=[v*512*i for v in grid]
            old=None
            for r,x in enumerate(tests,1):
                a=x*i*j
                old=prune(old,hits(P,a,p),hits(Q,a,q),a,b)
                assert old is not None
                if r==1:
                    # The strict midpoint mismatch excludes P=Q. Truncate the
                    # negative half-line at the smallest finite surviving endpoint.
                    if old:
                        lo=old[0][0];cut=-rho/(1-rho)
                        old=meet(old,([(lo,cut)] if lo<=cut else [])+[(rho/(1+rho),F(1,2))])
                    first+=int(not old)
                if not old:break
            assert not old,(i,j,old)
            count+=r;maximum=max(maximum,r)
            hist[r]=hist.get(r,0)+1
    assert sum(hist.values())==16384
    return dict(tested=16384,survivors=0,queries=count,largest_test=maximum,at_first=first,
                p_radius=p,q_radius=q,tolerance=b,rho_minimum=str(rho))

def constructive():
    out=[]
    for n in range(1024,2049):
        # Units are 1/1024. If Q would exceed 2, take the upper adjacent H.
        a=8*round(F(n,8))
        if a+8*(n-a)>2048:a=8*((n+7)//8)
        b=a+8*(n-a)
        assert a%8==b%8==0 and 1024<=a<=2048 and 512<=b<=2048
        assert abs(a-n)*256<=n and 7*a+b==8*n
        out.append((n,a,b))
    return out

def main(out):
    out=Path(out);out.mkdir(exist_ok=True,parents=True)
    rows=constructive()
    with (out/'half_source.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('x_ticks','primary','secondary'))
        w.writerows(rows)
    stats=obstruction()
    with (out/'half_source.json').open('w',encoding='ascii',newline='\n') as f:
        json.dump(stats,f,indent=2);f.write('\n')
    print(stats)
if __name__=='__main__':
    import sys
    main(sys.argv[1] if len(sys.argv)>1 else ROOT/'analysis')
