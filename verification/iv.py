"""Outward-rounded interval arithmetic on numpy arrays (IEEE double).  Each single operation + - * / sqrt is rounded to nearest
and then widened by one unit in the last place.  Long sums are either exact and rounded once (sum, by math.fsum) or ordinary sums that
are widened by an a-priori error bound (sumlast).  exp, cosh, sin, cos and pi are built from these operations; no library exp, sin or
log is used in this file."""
import numpy as np, math
from fractions import Fraction
inf=np.inf
dn=lambda x:np.nextafter(x,-inf); up=lambda x:np.nextafter(x,inf)
class I:
    __slots__=('lo','hi'); __array_ufunc__=None
    def __init__(s,lo,hi=None): s.lo=np.asarray(lo,float); s.hi=s.lo if hi is None else np.asarray(hi,float)
    def __add__(a,b): b=iv(b); return I(dn(a.lo+b.lo),up(a.hi+b.hi))
    __radd__=__add__
    def __neg__(a): return I(-a.hi,-a.lo)
    def __sub__(a,b): b=iv(b); return I(dn(a.lo-b.hi),up(a.hi-b.lo))
    def __rsub__(a,b): return iv(b)-a
    def __mul__(a,b):
        b=iv(b); p=(a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi)
        return I(dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3]))),up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3]))))
    __rmul__=__mul__
    def inv(b):
        assert ((b.lo>0)|(b.hi<0)).all(); return I(dn(1/b.hi),up(1/b.lo))
    def __truediv__(a,b): return a*iv(b).inv()
    def __rtruediv__(a,b): return iv(b)*a.inv()
    def __getitem__(a,k): return I(a.lo[k],a.hi[k])
    def sq(a):
        m=np.where((a.lo<=0)&(a.hi>=0),0.,np.minimum(abs(a.lo),abs(a.hi))); M=np.maximum(abs(a.lo),abs(a.hi)); return I(np.maximum(dn(m*m),0),up(M*M))
    def sqrt(a): assert (a.lo>=0).all(); return I(np.maximum(dn(np.sqrt(a.lo)),0),up(np.sqrt(a.hi)))
    def __abs__(a): return I(np.where((a.lo<=0)&(a.hi>=0),0.,np.minimum(abs(a.lo),abs(a.hi))),np.maximum(abs(a.lo),abs(a.hi)))
    def sum(a):                                         # one-dimensional: exact sums (fsum), rounded outward
        return I(dn(math.fsum(a.lo.ravel())),up(math.fsum(a.hi.ravel())))
    def sumlast(a):                                     # along the last axis, a-priori bound n*2^-53*sum|x| (doubled)
        n=a.lo.shape[-1]; e=2*n*2.0**-53
        return I(dn(a.lo.sum(-1)-up(e*abs(a.lo).sum(-1))),up(a.hi.sum(-1)+up(e*abs(a.hi).sum(-1))))
def iv(x):
    if isinstance(x,I): return x
    if isinstance(x,(int,np.integer)) and abs(int(x))<2**53: return I(float(x))
    if isinstance(x,str):                               # exact decimal
        return frac(Fraction(x))
    return I(x)
def frac(q): f=float(q); return I(f) if Fraction(f)==q else I(dn(f),up(f))
def imin(a,b): return I(np.minimum(a.lo,b.lo),np.minimum(a.hi,b.hi))
def imax(a,b): return I(np.maximum(a.lo,b.lo),np.maximum(a.hi,b.hi))
def _expsmall(r):                                       # |r| <= 0.1 : Taylor to degree 11, remainder < 1e-20
    assert (abs(r).hi<=.1).all(); s=I(np.ones_like(r.lo))
    for j in range(11,0,-1): s=1+s*r/j
    return s+I(-1e-20,1e-20)
def exp(x):
    x=iv(x); sm=(x.lo>=-.1)&(x.hi<=.1); far=x.hi<-90.; md=~(sm|far); k=1024.
    z=_expsmall(I(np.where(sm,x.lo,0.),np.where(sm,x.hi,0.)))
    y=_expsmall(I(np.where(md,x.lo/k,0.),np.where(md,x.hi/k,0.)))    # division by a power of two is exact
    for _ in range(10): y=y.sq()
    return I(np.where(sm,z.lo,np.where(far,0.,y.lo)),np.where(sm,z.hi,np.where(far,1e-39,y.hi)))     # exp(-90) < 1e-39
def one_minus_exp(x):                                   # 1-exp(-x), x>0, small relative error also for small x
    sm=x.hi<=.1; u=I(np.where(sm,x.lo,0.),np.where(sm,x.hi,0.)); s=I(np.ones_like(u.lo))
    for j in range(12,1,-1): s=1-s*u/j
    s=u*(s+I(-1e-20,1e-20)); t=1-exp(-x); return I(np.where(sm,s.lo,t.lo),np.where(sm,s.hi,t.hi))
def cosh(x): e=exp(x); return (e+1/e)*.5
def machin():                                           # pi = 16 atan(1/5) - 4 atan(1/239), exact rationals
    def at(n):
        s=Fraction(0)
        for j in range(40): s+=Fraction((-1)**j,(2*j+1)*n**(2*j+1))
        return s
    q=16*at(5)-4*at(239); return I(dn(float(q)),up(float(q)))
PI=machin(); C=4/PI
def sincos(x):                                          # 0 <= x <= 2, Taylor, remainder < 2^26/26!
    x=iv(x); assert (x.lo>=0).all() and (x.hi<=2).all(); z=x.sq(); s=I(np.ones_like(x.lo)); c=I(np.ones_like(x.lo))
    for j in range(12,0,-1): s=1-s*z/((2*j)*(2*j+1)); c=1-c*z/((2*j-1)*(2*j))
    e=I(-2e-19,2e-19); return x*(s+e),c+e
def Ering(x):
    """E(1,e^-x), x>0: (2/pi)(1+s) * ellipticE, by the arithmetic-geometric mean; E = (1+s)(1-sum 2^(n-1) C_n^2)/AGM."""
    x=iv(x); s=exp(-x); A=I(np.ones_like(x.lo)); B=one_minus_exp(x)/(1+s); S=(1-B.sq())*.5; pw=1.
    for _ in range(9):
        D=(A-B)*.5; A,B=(A+B)*.5,(A*B).sqrt(); S=S+pw*D.sq(); pw*=2
    assert (abs(A-B).hi<2e-11).all()                    # later terms: sum <= 2^10 (|A-B|/2)^2 < 1e-18
    return (1+s)*(1-S-I(0.,1e-18))/I(np.minimum(A.lo,B.lo),np.maximum(A.hi,B.hi))
