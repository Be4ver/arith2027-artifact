"""Check the rational boxes and optionally regenerate the complete FP8 sieve.
The external C++ checker rounds sets of beta indices outwards. It reads
only integer box endpoints. Nothing is required from the Python sieve.
"""
import csv,io,subprocess,sys,argparse
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from itertools import product
ROOT=Path(__file__).resolve().parents[1]
H=10**7

def up(x):
    return -(-x.numerator//x.denominator)
def sqrt_up(x):
    a=isqrt((H*H*x.numerator)//x.denominator)
    a+=int(a*a*x.denominator<H*H*x.numerator)
    assert (a-1)**2*x.denominator<H*H*x.numerator<=a*a*x.denominator
    return F(a,H)

def boxes(t):
    m=2**(t-1)
    square=F(1,2**(3*t))
    tau=sqrt_up(F(508,1000)**2*square)
    # Upper bounds on (1+T/2)(1+T/128)-1 and (T/2)(1+T/128)^2.
    T=F(isqrt(10**36//2**(3*t))+1,10**18)
    assert T*T>square and (1+T/2)*(1+T/128)-1<=tau
    assert T/2*(1+T/128)**2<=tau<F(1,2*m+1)
    for i in range(32):
        r0,r1=F(i,32),F(i+1,32)
        D=sqrt_up(4*tau*r1)*(1+tau)/(1-tau)**2
        assert D<1 and (D*(1-tau)**2)**2>=4*tau*r1*(1+tau)**2
        for j in range(16):
            a=1-F(j+1,16)*D
            b=1+(1-F(j,16))*D
            lo=a*(1-tau);hi=b*(1+tau)
            if hi*m<lo*(m+1):
                yield i,j,0,0,0,0,0
                continue
            assert r0>0
            Q=tau+sqrt_up(4*tau/r0)
            assert (Q-tau)**2*r0>=4*tau
            assert F(1,8)<lo and hi<2 and Q<F(7,8)
            row=(i,j,int(lo*H),up(hi*H),int(Q*H),int(a*H),up(b*H))
            assert 0<row[2]<=H*lo and H*hi<=row[3]<2*H
            assert H*Q==row[4] and 0<row[5]<=H*a and H*b<=row[6]<2*H
            yield row

def check(t,exe,root):
    m=2**(t-1)
    tol=int(H*sqrt_up(F(508,1000)**2/2**(3*t)))
    pars=list(boxes(t))
    assert len(pars)==512
    assert all(row[:2]==divmod(i,16) for i,row in enumerate(pars))
    folder=root/'certificates/lower'
    file=folder/f't{t}.csv'
    if exe:
        data=f'{t} {tol}\n'+''.join(' '.join(map(str,row))+'\n' for row in pars)
        result=subprocess.run([exe],input=data.encode('ascii'),stdout=subprocess.PIPE,check=True)
        folder.mkdir(exist_ok=True,parents=True)
        file.write_bytes(result.stdout.replace(b'\r\n',b'\n'))
    phases=sorted({F(i if i>=j else 2*i,j) for i,j in product(range(m,2*m),repeat=2)})
    count=0
    largest=0
    active=sum(bool(row[4]) for row in pars)
    eliminated=[j for j,row in enumerate(pars) if not row[4]]
    with file.open('r',encoding='ascii',newline='') as fp:
        rows=csv.reader(fp)
        assert next(rows)==['gamma']+[f'b{j}' for j in range(512)]
        for phase in phases:
            label,*cells=next(rows)
            cells=list(map(int,cells))
            assert F(label)==phase and len(cells)==512 and min(cells)>=0 and max(cells)<=4097
            assert [j for j,c in enumerate(cells) if c==0]==eliminated
            count+=sum(cells);largest=max(largest,max(cells))
        assert next(rows,None) is None
    return dict(t=t,phases=len(phases),tau_ticks=tol,active_boxes=active,
                tested=len(phases)*active,total_probes=count,max_probes=largest,
                max_q_ticks=max(row[4] for row in pars),remaining=0)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--exe',type=Path,help='Run the independent integer sieve executable.')
    a.add_argument('--out',type=Path,default=ROOT)
    args=a.parse_args()
    if not __debug__: raise RuntimeError('Use Python with assertions enabled')
    rows=[]
    for t in range(3,8):
        row=check(t,args.exe.resolve() if args.exe else None,args.out)
        rows.append(row)
        label='Recomputed elimination' if args.exe else 'Archived counts (box geometry checked)'
        print(label,row,flush=True)
    fp=io.StringIO()
    w=csv.DictWriter(fp,fieldnames=rows[0],lineterminator='\n')
    w.writeheader();w.writerows(rows)
    path=args.out/'analysis/short_formats.csv'
    data=fp.getvalue().encode('ascii')
    if args.exe:
        path.parent.mkdir(exist_ok=True,parents=True)
        path.write_bytes(data)
    else:
        assert path.read_bytes()==data
        print('Validated boxes and recorded lengths only. Use --exe for full elimination.')
if __name__=='__main__':main()
