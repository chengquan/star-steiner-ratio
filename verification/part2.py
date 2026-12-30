"""Thin rings: every constant of Sections 5 to 8 of the paper with outward-rounded intervals.  Called by prove.py D (needs Vk_upper.npy of part B)."""
import numpy as np
from fractions import Fraction as F
from iv import *
# free parameters
g=F('3.8'); M=1+g/2; p=(1+g)/2; EPS=F('1.5e-8'); A=F('1.5e-7')
ETA0=F('0.021'); BETA=F('5.4'); XX=F('0.373'); UU=F('0.835'); EP=F('0.42'); TMEAN=F('0.001'); TSUP=F('0.0025')
KM=200000
def run(verbose=False):
    q=frac; one=I(1.); eps=q(EPS); a=q(A); k=np.arange(1,KM+1.); ki=I(k)
    d=(8/PI)/(4*ki.sq()-1); d1=d[0]
    Vs=np.load('Vk_upper.npy'); assert len(Vs)==60
    # windows for k>60: s_k = s0 (k/61)^-a rounded to a double, capped by 0.7 ; V_k <= s sqrt(pi) (K^4+K^2/s^2+3/(4 s^4))^(3/4)/(2 cos alpha), K=k+3/2+p
    x1=(F(121,2)-p)/2; al=F(3,2)*p*F('0.65')*(1/x1**2+1/x1); assert al<F('0.0841'); icos=1/(1-q(al).sq()/2)
    K=ki+q(F(3,2)+p); FAM=[]
    for aa,s0 in ((.4,.03),(.4,.06),(.4,.12),(.6,.03)):
        s=np.minimum(s0*(k/61)**-aa,.7); u=1/I(s).sq(); w=(K.sq().sq()+K.sq()*u+.75*u.sq()).sqrt(); w=w*w.sqrt()
        V=(I(s)*PI.sqrt()*w*icos*.5).hi; V[:60]=Vs; L=(a*I(np.maximum((u*.5).hi,100.))).hi; L[:60]=(100*a).hi; FAM.append((I(V),I(np.minimum(L,1.))))
    lo1=lambda xs:min(xs,key=lambda z:float(z.hi))
    def R(f): return lo1([(eps*(f.sq()*v).sum()).sqrt()+(f*l).sum() for v,l in FAM])      # |sum f_k xi_k| <= R(|f|)
    def R2(f): return lo1([2*eps*I((f*v).hi.max())+2*(f*l.sq()).sum() for v,l in FAM])       # sum f_k |xi_k|^2, f>=0
    rho=R(1/ki.sq())+q(F(1,KM)); errd=R(d)+(4/PI)/(2*KM+1); v0,l0=FAM[0]; mom=I(np.minimum(((eps*v0[:60]).sqrt()+l0[:60]).hi,1.))
    # weights
    e0=q(ETA0); ex=exp(q(M*ETA0)); om=(ex-1)/e0*a.sqrt()+a/e0.sq(); S=1/(1-om)
    sup=lambda f0,r,mx: lo1([f0+r+mx*om,ex*(f0+r)])*S
    dbl=lambda f0,r,mx: lo1([f0+r+mx*(2*om+om.sq()),ex.sq()*(f0+r)])*S.sq()
    q2=(mom[1]+om)*S; dm=exp(e0/2)*a.sqrt()/2*ex*S; mb=1-dm
    es=imax(exp(e0/2)/mb-1,1-exp(-e0/2)/(1+dm)); es=I(es.hi); hs=1/(1-es); mu=exp(e0)*ex*S*a/4/mb.sq(); rB=(2*mu).sqrt(); z0=1+(es*hs).sq(); H0=4*(1+es)/C
    beta,x,ep=q(BETA),q(XX),q(EP); sn,cs=sincos(q(UU)); sn2,_=sincos(q(2*UU)); kap=1/sn; y0=2*(1+ep); assert (y0-2*kap).lo>0
    # majorants of y_max * D/sqrt(D^2+4N^2)
    rows=[l.split() for l in open('poisson_certificate.txt')]; need=[2*es*hs,2*q(TMEAN)*hs,2*q(TSUP)*hs,4*es*hs]; m=[]
    for i,nd in enumerate(need):
        D=q(F(rows[3*i][0])); assert D.lo>=nd.hi,(i,D.lo,nd.hi); a0=q(F(rows[3*i][1])); dl=[F(z) for z in rows[3*i+1]]; aj=[F(z) for z in rows[3*i+2]]; assert min(aj)>=0
        n=np.r_[0,np.geomspace(float(D.lo)*3e-3,2,6000)]; n[-1]=2.; Ni=I(n); f=imax(y0-kap*Ni,I(0.))*D/(D.sq()+4*Ni.sq()).sqrt()
        P=a0; f0=a0; fk=I(np.zeros(KM))
        for z,w in zip(dl,aj):
            r=q(1-z); de=q(z); P=P+q(w)*(1-r.sq())/(de.sq()+r*Ni[1:].sq()); f0=f0+q(w)
            b=up(np.cumprod(np.full(KM,float(r.hi)))*(1+1e-10))+1e-300      # r^k; relative rounding error of cumprod <= KM*2^-53 < 3e-11
            fk=fk+2*q(w)*I(np.zeros(KM),b)
        assert (P.lo>=f.hi[:-1]).all(),('majorant',i,(P.lo-f.hi[:-1]).min()); fk=I(up(fk.hi)); m.append((f0,R(fk)+1e-12,R2(fk)+1e-12))
    Us=[sup(f,r,y0) for f,r,_ in m]; Ud=[dbl(f,r2,y0) for f,_,r2 in m]
    supeta=H0*(Us[0]+Us[2]+y0*mu/q(TSUP).sq()); meaneta=2*H0*(Ud[1]+mu.sqrt()/q(TMEAN)*Us[1])
    epsmax=(beta*es+supeta)*hs; em=(beta*mu.sqrt()+meaneta)*hs
    A0=q(2*UU); A1=4*(1-cs); A2=2*A0-2*sn2
    m2=(4*A0-4*kap*A1+kap.sq()*A2)/PI; m1=(2*A0-kap*A1)/PI; mi=(4*A0-(2*kap+2*d1)*A1+kap*d1*A2)/PI
    C2=(8*kap+4*A0*kap*(kap+1))/PI; C1=(16*kap+4*kap*A0)/PI; CI=(8*kap+2*A0*(2*kap*d1+kap+d1))/PI
    Y2=dbl(m2,rho*C2,I(4.))+em*sup(4*m1,rho*C1,I(8.))+4*em*ep; Y=Y2.sqrt()
    J=(dbl(mi,rho*CI,I(4.))+2*em*sup(2-d1*C,d1*errd,I(2.)))/C.sq()
    n=24; j=np.arange(2,n+1); qq=np.r_[1.,np.minimum(1,((mom[:2*n]+om)*S).hi)]; sd=d[j-1].sqrt().hi
    X=up(up(sd[:,None]*sd)*up(qq[abs(j[:,None]-j)]+qq[j[:,None]+j]))/2; ww,vv=np.linalg.eigh(X); v=abs(vv[:,-1])+1e-6
    lam=I(max(float((I(X[i])*I(v)).sum().hi/dn(v[i]))*(1+1e-14) for i in range(n-1)))+(4/PI)/(2*n+1)
    rq=(1+q2).sqrt()
    cG=-1+x+z0*J
    cB=-C/2-beta*C/2+(beta-1)*d1*(1+q2)/4+z0*d1/C*rq*Y+beta.sq()*lam/(8*x)+z0*kap+(beta+2)*d1*rB
    s=exp(-e0)/mb.sq(); assert s.hi<1; tt=e0-2*dm*(1+dm)*1.001; assert (exp(-tt)-s).lo>0     # s < exp(-tt)
    gain=C-Ering(I(tt.lo[None],tt.hi[None]))[0]
    er=(errd+C*om)*S+2*mu.sqrt()+mu; ost=beta*C*(1+es)*mu.sqrt()
    CC=2*(1+es)*hs+(s+(1+es).sq())*hs.sq()+C; oeta=rB*(2*z0*(1+es)/C*Y+H0/2*CC*(y0*Ud[3]).sqrt()); ob=rB*((beta+2)*d1*rq/2+2*z0*d1/C*Y)
    go=C-Ering(I(e0.lo[None],e0.hi[None]))[0]; outer=(errd+C*om+exp(e0)*a.sqrt()*ex+q(F('1.85'))*a/e0.sq())*S
    if verbose:
        for nme in 'rho errd om es mu z0 H0 q2 supeta meaneta epsmax em kap Y J lam cG cB gain er ost oeta ob go outer'.split():
            z=locals()[nme]; print(f'  {nme:8s} <= {float(z.hi):.6g}' if nme not in('gain','go') else f'  {nme:8s} >= {float(z.lo):.6g}')
    assert (epsmax-ep).hi<0; assert cG.hi<0; assert cB.hi<0; assert (er+ost+oeta+ob-gain).hi<0; assert (outer-go).hi<0
    # (u-c+1) u^-M <= 1.85 for u>0: maximum at u = (c-1)M/(M-1), M = 29/10; tenth powers
    assert M==F(29,10); u=(C-1)*q(M/(M-1)); v=(u-(C-1))/q(F('1.85')); v10=one; u29=one
    for _ in range(10): v10=v10*v
    for _ in range(29): u29=u29*u
    assert v10.hi<u29.lo
    print('  all five conditions proved: eps_Y < 0.42, cG < 0, cB < 0, sites far inside, sites outside')
    return dict(cG=cG,cB=cB)
