"""Proves every numerical inequality used in the paper with outward-rounded interval arithmetic (iv.py).
Usage: python prove.py [A1 A2 B C1 C2 D ...]; without argument all parts.  Stops with an error if anything fails."""
import sys,time,os,numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from iv import *
parts=sys.argv[1:] or ['A1','A2','B','C1','C2','D']; t0=time.time()
rows=[l.split() for l in open('pair_certificate.txt')]
g=Fraction(rows[0][0]); assert (g,rows[0][1],rows[0][2])==(Fraction('3.8'),'0.1','0.02')
vec=lambda r:I(*[np.array(v) for v in zip(*[(float(iv(s).lo),float(iv(s).hi)) for s in r])])
mu,m1,m2=map(vec,rows[1:]); assert sum(Fraction(s) for s in rows[3])==Fraction(1,4)
lam1=frac(sum(Fraction(s) for s in rows[2]))
p=(1+g)/2; M=1+g/2; EPS=Fraction('1.5e-8'); kappa=iv('0.02'); sqpi=PI.sqrt()
def aseq(N):                       # a_n = (-1/2)_n/n!
    lo=np.empty(N);hi=np.empty(N); x=I(1.)
    for n in range(N):
        lo[n],hi[n]=x.lo,x.hi; x=x*frac(Fraction(2*n-1,2*n+2))
    return I(lo,hi)
aa=aseq(2600); a100=float((abs(aa[100])*1000).hi)      # |a_n| <= a100 n^-1.5 for n>=100, since |a_n| n^1.5 decreases
def coef(k,p,NT):
    cn=-2*aa[:NT]*aa[k:NT+k]; n=np.arange(NT); base=frac(Fraction(2*k-1,2)-p); return cn,base+2*n,frac(Fraction(2*k-1,2)+p)+2*n
def tailT(NT): return up(up(2*a100*a100)/(3*(NT-1.)**3)*1.0001)     # sum_{n>=NT} 2 a100^2 n^-3 (1/L- + 1/L+), and 1/L- + 1/L+ <= 1/n because (2n+k-1/2)(k-1/2) >= p^2
def Tcell(k,p,w0,w1,NT):
    """lower bound of T_k on the cells [w0,w1]; term by term: L/(L^2+w^2) is monotone in w."""
    cn,l1,l2=coef(k,p,NT); w0=I(np.asarray(w0)[...,None]); w1=I(np.asarray(w1)[...,None]); s0=w0.sq(); s1=w1.sq(); out=0
    for L in (l1,l2):
        q0=L/(L.sq()+s0); q1=L/(L.sq()+s1)            # value at both ends; the range is their hull
        P=I(np.minimum(q0.lo,q1.lo),np.maximum(q0.hi,q1.hi)); out=out+(cn*P)
    return dn(out.sumlast().lo-tailT(NT))
def positive(k,p,extra,wmax,label,NT=2500):
    """march: T_k + extra > 0 on [0,wmax]; extra(w0,w1) lower bound on the cell"""
    w=0.; n=0; h=2e-3; least=9
    while w<wmax:
        w0=w+h*np.arange(16); w1=w+h*np.arange(1,17); v=Tcell(k,p,w0,w1,NT)+extra(w0,w1); v=dn(v)
        if v.min()>0: least=min(least,float((v*(1+w0)**3).min())); w=float(w1[-1]); n+=16; h*=1.3
        else: h/=2; assert h>1e-7,(label,w,v.min())
        w0=None
    print(f'  {label}: > 0 on [0,{wmax}], {n} cells, least (1+w)^3*value {least:.2e}  [{time.time()-t0:.0f} s]',flush=True)
def gauss(mm,sign=1):
    amp=mm*(PI/mu).sqrt()
    def f(w0,w1):
        e0=exp(-I(w0[:,None]).sq()/(4*mu)); e1=exp(-I(w1[:,None]).sq()/(4*mu)); v=amp*I(e1.lo,e0.hi)
        s=v.sumlast(); r=s-kappa*sqpi*exp(-I(w0).sq()/4); return r.lo
    return f
if 'A1' in parts:
    print('A1. Theorem 2 (g=2), inequalities (11) and (12)')
    lam=iv('0.196'); sh=2*lam*sqpi
    positive(1,Fraction(3,2),lambda w0,w1:dn((sh*exp(-I(w1).sq())).lo),2.46,'(11)')
    t=np.r_[np.arange(0,.1,1e-4),np.arange(.1,6.0005,.002)]; T=I(t); h=I(t[1:])-I(t[:-1])
    E_=Ering(T[1:]); E_=I(np.r_[C.lo,E_.lo],np.r_[C.hi,E_.hi]); c2=iv('1.2733')
    f=c2*cosh(2*T)-E_*exp(T/2)*cosh(1.5*T)-lam*(cosh(T)-exp(-T.sq()/4))
    loss=h.sq()/8*(4*c2*cosh(2*T[1:])+lam/2); cell=dn(np.minimum(f.lo[1:],f.lo[:-1])-loss.hi); assert cell.min()>0
    print(f'  (12): holds on [0,6], {len(h.lo)} cells, least margin {cell.min():.2e}  [{time.time()-t0:.0f} s]')
if 'A2' in parts:
    print('A2. (13): transforms of P_1, P_2 minus that of 0.02 exp(-t^2)')
    for k,mm in ((1,m1),(2,m2)):
        positive(k,p,gauss(mm),200.,f'(13) k={k}')
        # w>=200: T_k >= 2 cos(alpha)(K^2+w^2)^(-3/2), K=k+7/2+p, alpha<=1.5p(2/y+1.3/y^2), y=w/2
        y=100; al=frac(Fraction(3,2)*p*(Fraction(2,y)+Fraction('1.3')/y**2)); K=frac(Fraction(2*k+7,2)+p)
        left=2*(1-al.sq()/2)/((1+(K/200).sq())*(1+(K/200).sq()).sqrt())
        right=(abs(mm)*(PI/mu).sqrt()*exp(-iv(40000)/(4*mu))).sum()*200**3; ka=kappa*sqpi*exp(I(-90.))*200**3
        assert left.lo>(right+ka).hi and 6*mu.hi.max()<200.**2       # w^3 exp(-w^2/4mu) decreases for w^2 > 6 mu
        print(f'  far part w>=200: {float(left.lo):.4f} > {float((right+ka).hi):.1e}')
if 'B' in parts:
    print('B. (14) for k=3..60: T_k > 0 on [0,8], and V_k')
    q=1/64; w0=np.arange(0,8,q); w1=w0+q; V=[]; NT=500; sq2=None
    al=frac(Fraction(3,2)*p*(Fraction(1,4)+Fraction('0.65')/16)); assert al.hi<1.06     # cos > 0.488
    for k in range(3,61):
        low=Tcell(k,p,w0,w1,NT); assert low.min()>0,(k,low.min())
        s=(exp(-I(w0).sq()/2)/I(low)*q).sum(); K=float(k+1.5+float(p))
        V.append(up(s.hi+(K*K+100)**1.5*1e-11))      # tail w>=8 : int e^{-w^2/2}(K^2+w^2)^{3/2}/0.97 dw < 1e-11 (K^2+100)^{3/2}
    np.save('Vk_upper.npy',np.array([50.,50.]+V))
    print(f'  V_3={V[0]:.3f} V_4={V[1]:.3f} V_10={V[7]:.1f} V_60={V[57]:.0f}; angle for w>=8 at most {float(al.hi):.3f}  [{time.time()-t0:.0f} s]')
if 'C1' in parts or 'C2' in parts:
    print('C. Inequality (15): S-|Z1|-|Z2| >= 0.1 min(t^2,0.01) - 1.5e-8')
    t=[0.]
    while t[-1]<.1: t.append(min(t[-1]+max(4e-6,.01*t[-1]),.1))
    t=np.array(t+list(np.arange(1,2951)*.002+.1)); T=I(t); h=I(t[1:])-I(t[:-1])
    E_=Ering(T[1:]); E_=I(np.r_[C.lo,E_.lo],np.r_[C.hi,E_.hi]); Mi=frac(M); r1=frac(g/2); r2=frac(g/2-1)
    base=C*cosh(Mi*T)-E_*exp(T/2)*cosh(frac(p)*T)-iv('0.1')*I(np.minimum(T.sq().lo,dn(.01)),np.minimum(T.sq().hi,up(.01)))+frac(EPS)
    G=exp(-T.sq().__getitem__((slice(None),None))*mu); N1=lam1*cosh(r1*T)-(m1*G).sumlast(); N2=cosh(r2*T)*.25-(m2*G).sumlast()
    z=(I(t[:-1]).sq())[:,None]*mu; dg=I(np.zeros_like(z.lo),np.where(z.lo>2,(2*mu*(2*z-1)*exp(-z)).hi,(2*mu).hi+0*z.lo))
    dd=((abs(m1)+abs(m2))*dg).sumlast()+abs(lam1)*r1.sq()*cosh(r1*T[1:])+r2.sq()*cosh(r2*T[1:])*.25+C*Mi.sq()*cosh(Mi*T[1:]); loss=(h.sq()/8*dd).hi
    worst=9
    for s1 in (1,-1):
        for s2 in (1,-1):
            f=(base-s1*N1-s2*N2).lo; cell=dn(np.minimum(f[1:],f[:-1])-loss); worst=min(worst,cell.min()); at=t[cell.argmin()] if cell.min()==worst else at
    assert worst>0,(worst,at)
    b=(abs(m1).sum()+abs(m2).sum()+abs(lam1)+1).hi; far=iv('0.13')*exp(frac((M-g/2)*Fraction('5.99'))); assert t[-1]>=5.99 and far.lo>b,b
    print(f'  far part t>=6: {float(far.lo):.2f} > {float(b):.2f}')
    print(f'  holds on [0,{t[-1]:.2f}], {len(h.lo)} cells, least margin {worst:.2e} at t={at:.2e}  [{time.time()-t0:.0f} s]')
if 'D' in parts:
    import part2; part2.run(verbose=True); print(f'[{time.time()-t0:.0f} s]')
print('ALL REQUESTED PARTS PROVED:',' '.join(parts))
