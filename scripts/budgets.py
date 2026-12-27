"""An independent rational certificate for every counting window, for a continuum of r.
Polynomial coefficients are stored in ascending powers of r. No sampling is used.
"""
from fractions import Fraction as Q
from pathlib import Path
import json,sys

class P(tuple):
    def __new__(cls,x):
        return super().__new__(cls,x if isinstance(x,tuple) else (Q(x),))
    def __add__(self,x):
        a,b=self,P(x)
        n=max(len(a),len(b))
        return P(tuple(i+j for i,j in zip(tuple(a)+(0,)*(n-len(a)),tuple(b)+(0,)*(n-len(b)))))
    __radd__=__add__
    def __neg__(self):return P(tuple(-x for x in self))
    def __sub__(self,x):return self+(-P(x))
    def __rsub__(self,x):return -self+P(x)
    def __mul__(self,x):
        x=P(x)
        out=[Q(0)]*(len(x)+len(self)-1)
        for i,a in enumerate(self):
            for j,b in enumerate(x):out[i+j]+=a*b
        return P(tuple(out))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0 and type(n)==int
        return P(1) if n==0 else self*self**(n-1)
    def __truediv__(self,x):return self*(1/Q(x))

def certificate(name,values,limit):
    r=P((Q(0),Q(1)))
    u=r**2
    T=r**3
    c,d,A,B,R,l,H,J,z,top,alpha,bot,omega,s,v,L,M,K,delta,slack=map(P,values)
    e=c*T
    # All inequalities below have the form p(r)>0. A few non-strict tests
    # allow the zero polynomial. Positive denominator factors are checked.
    polys={}
    def check(key,expr,strict=True):
        a=P(expr)
        first=next((i for i,x in enumerate(a) if x),len(a))
        if first==len(a):
            assert not strict,(name,key)
            polys[key]=dict(equality=True)
            return
        q=Q(0)
        for k in reversed(a[first:]):
            q=k+min(q,Q(0))*limit
        assert q>0 or (not strict and q==0),(name,key,a,q)
        polys[key]=dict(degree_removed=first,remaining_lower=str(q),
                        coefficients=[str(x) for x in a])
    for tag,x in [('c',c),('d',d),('A',A),('R',R),('J',J),('z',z),('top',top),('bot',bot),
                  ('K',K),('fill_factor',delta),('slack',slack)]:
        check(tag,x)
    for tag,x in [('B_ge_A',B-A),('l_ge_1',l-1),('H_ge_l',H-l),('H_le_2',2-H),
                  ('alpha',alpha-Q(2,3)),('omega',omega-Q(2,3)),('s_ge_l',s-l),
                  ('v_ge_s',v-s),('M_ge_1',M-1),('last_target',2-v*M),
                  ('small_error',1-3*e),('fill',d-c-(1+e)*delta/128),
                  ('fold',K-(1+delta*T/128)**2),('wedge',R**2-4*e),
                  ('below',1-d*T-K*R-(1+e)*A),('above',(1-e)*B-1-d*T-K*R),
                  ('primary_binade',A*l-1),('room0',A*(H-l)-2*u-A*u*slack),
                  ('room',A*(H-l)-2*u-A*z*r*R),('margin',top-z-r*H*K),
                  ('large_a',alpha*(1-e-alpha)-4*c*top**2*r),
                  ('small_Z',omega*(1-e-omega)-4*c*bot**2*r),
                  ('secondary_binade',(bot*A-K*r)*s-bot),
                  ('room1',A*(v-s)-2*u-A*(2*d*T*v*M+u*slack)),
                  ('scale',L-2*d*v),('phase',M*bot*J-L)]:
        check(tag,x,False)
    check('jump',2-(K*J+2*B*d*r)*H-B*slack)
    check('volume',z*J-d*H*((K*J+2*B*d*r)*H+B*z*r*J))
    check('lower',omega*J-4*c*bot)
    check('one_word1',(4-B*slack)*alpha-(K*4*c*top+4*B*d*r*alpha)*v)
    check('one_word2',(4-B*slack)*bot-(K*L+4*B*d*r*M*bot)*v)
    check('contradiction',bot*J-d*v)
    return dict(upper_r=str(limit),number=len(polys),margins=polys)

def all_rows():
    r=P((Q(0),Q(1)))
    out={}
    fixed={
        'fine':('7/8 .883 .993 1.007 .0062 1.008 1.010 1.94 .940 .963 .92 .53 .97 1.054 1.056 1.87 1.82',45),
        'medium':('2/3 .675 .970 1.030 .0260 1.033 1.045 1.82 .815 .885 .84 .57 .90 1.170 1.180 1.60 1.57',16)}
    for name,(vals,b) in fixed.items():
        out[name]=certificate(name,(vals+' 1.00001 1 1/10000').split(),Q(1,b))
    out['moving']=certificate('moving',[1-32*r,1-31*r,1-4*r,1+4*r,r,1+8*r,1+9*r,2-26*r,
        1-6*r,1,1-6*r,'1/2',1-6*r,1+8*r,1+9*r,2-44*r,2-18*r,1+r,r,r],Q(1,256))
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions required')
    report=all_rows()
    dest=Path(sys.argv[1])
    dest.mkdir(exist_ok=True,parents=True)
    (dest/'budgets.json').write_bytes((json.dumps(report,indent=2)+'\n').encode('ascii'))
    print('Rational polynomial margins per row',{k:v['number'] for k,v in report.items()})
