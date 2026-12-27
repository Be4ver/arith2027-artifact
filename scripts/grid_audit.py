"""Exact one-dimensional certificate for the particular binary16 encoder.
No accelerator outputs enter this test. All comparisons are over integers.
"""
from fractions import Fraction
from pathlib import Path
import json,sys
def nearest(n,d):
    q,r=divmod(n,d)
    return q+int(2*r>d or (2*r==d and q%2))

def common(n):
    # x=n/2^23. P,Q returned as nonnegative multiples of 1/1024.
    assert 8388608<=n<16777216
    g,A,B=(1,1260,1280) if n*1000<=1444*8388608 else (2,605,1750)
    def option(i):
        t=461*n-453*i*8192
        j=g*nearest(t,6*g*8192)
        assert 1024<=j<=2048*g and (j<2048 or j%2==0)
        score=6*g*A*(8192*i-n)**2+4096*B*abs(6*8192*j-t)
        return score,i,j
    i=n//8192
    return min(option(i),option(i+1))[1:]



def choice(n):
    # Independent rational scoring. Ties of the Q index go to the even index.
    g,A,B=(1,1260,1280) if 1000*n<=1444*(2**23) else (2,605,1750)
    step=49152*g
    def score(p):
        diff=8192*p-n
        target=8*n-453*diff
        q=(2*target+step)//(2*step)
        if 2*abs(target-q*step)==step:q-=q%2
        rem=abs(target-q*step)
        assert rem*2<=step and 1024<=p<=2048
        q*=g
        assert 1024<=q<=2048*g and (q<2048 or q%2==0)
        return A*6*g*diff*diff+B*4096*rem,p,q
    lo=min(n>>13,2047)
    score,p,q=min(score(lo),score(lo+1))
    assert score<=12000*g*4096**2
    return p,q

def numerators(n,p,q):
    H=(906*p*p+9*q*q)*2**26-922*n*n
    U=H+4*n*max(0,922*n-8192*(906*p+12*q))
    assert U>=abs(H)
    return H,U

def check():
    N=8399874
    p,q=common(N)
    H,U=numerators(N,p,q)
    assert H==U and H>0 and (p,q)==(1026,1320)
    hits=[]
    for n in range(2**23,2**24+1):
        a,b=choice(n)
        if n<2**24:assert (a,b)==common(n)
        h,u=numerators(n,a,b)
        gap=H*n*n-u*N*N
        assert gap>=0
        if gap==0:hits.append(dict(n=n,p=a,q=b,H=h,U=u))
    assert any(t['n']==N for t in hits)
    worst=Fraction(H,922*N*N)
    return dict(numerator=N,p=p,q=q,H=H,U=U,ratio=str(worst),ppm=1.e6*float(worst),
                closed_count=2**23+1,device_encoder_count=2**23,
                endpoint=dict(n=n,p=a,q=b,H=h,U=u),equal_risk=hits)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    data=check()
    out=Path(sys.argv[1])
    out.mkdir(exist_ok=True,parents=True)
    (out/'worst.json').write_bytes((json.dumps(data,indent=2)+'\n').encode('ascii'))
    print(data)
