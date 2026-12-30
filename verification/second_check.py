"""Second proof of the same inequalities by other means (nothing is imported from the other programs).
 a: transforms by marching with a derivative bound, in double precision with a proven allowance for rounding
 c: the length inequalities with mpmath.iv (100 bits, a different interval library), other grids
 d: thin rings with mpmath.iv; sums over k by monotone blocks; majorants tested by squaring, in exact rational arithmetic
Usage: python second_check.py [a c d]"""
import sys,time,numpy as np
from fractions import Fraction as F
from mpmath import iv,mpf
iv.prec=100; t0=time.time(); parts=sys.argv[1:] or ['a','c','d']
R=lambda q:iv.mpf(q.numerator)/iv.mpf(q.denominator)
g=F('3.8'); p=(1+g)/2; M=1+g/2; pi=iv.pi; C=4/pi
rows=[l.split() for l in open('pair_certificate.txt')]; mu,m1,m2=[[F(z) for z in r] for r in rows[1:]]; lam1=sum(m1); assert sum(m2)==F(1,4)
cosh=lambda x:(iv.exp(x)+iv.exp(-x))/2
if 'a' in parts:
    NT=2500; an=np.ones(NT+80)
    for n in range(1,NT+80): an[n]=an[n-1]*(n-1.5)/n
    # rounding: a_n has relative error < 3n*2^-53, so every term of a sum has relative error < (6n+20)*2^-53; the terms fall like n^-4, the allowance rnd below covers this
    fm=[np.array([float(z) for z in v]) for v in (mu,m1,m2)]; nn=np.arange(NT)
    def co(k,pp): cn=-2*an[:NT]*an[k:NT+k]; return cn,k-.5+2*nn-pp,k-.5+2*nn+pp
    TAIL=.19/3/(NT-1.)**3*1.05
    def march(k,pp,G,DG,wmax,name):
        cn,l1,l2=co(k,pp); w=0.; n=0
        while w<wmax:
            q1=l1/(l1*l1+w*w); q2=l2/(l2*l2+w*w); S=(abs(cn)*(abs(q1)+abs(q2))).sum(); gv,ga=G(w); rnd=3e-12*(S+ga)     # > (3n+n+10)*2^-53*(sum of absolute terms)
            v=(cn*(q1+q2)).sum()+gv-TAIL-rnd; assert v>0,(name,w,v)
            h=.04*(1+w/10); w1=w+h; D=2*w1*(abs(cn)*(abs(l1)/(l1*l1+w*w)**2+l2/(l2*l2+w*w)**2)).sum()*1.0001+w1*1e-9+DG(w,w1)
            w+=min(h,.8*v/D); n+=1
        print(f'  a: {name}: > 0 on [0,{wmax}] in {n} steps [{time.time()-t0:.0f} s]',flush=True)
    sq=np.sqrt(np.pi)
    march(1,1.5,lambda w:(.196*2*sq*np.exp(-w*w),.7),lambda w,w1:.196*4*sq*w1*np.exp(-w*w),2.46,'Theorem 2, (11)')
    for k,mm in ((1,fm[1]),(2,fm[2])):
        am=np.sqrt(np.pi/fm[0])
        G=lambda w:((mm*am*np.exp(-w*w/4/fm[0])).sum()-.02*sq*np.exp(-w*w/4),(abs(mm)*am*np.exp(-w*w/4/fm[0])).sum()+.04*np.exp(-w*w/4))
        DG=lambda w,w1:(abs(mm)*am*w1/2/fm[0]*np.exp(-w*w/4/fm[0])).sum()*1.0001+.02*sq*w1/2*np.exp(-w*w/4)*1.0001
        march(k,float(p),G,DG,200.,f'inequality (13), k={k}')
    V=[]
    for k in range(3,61):
        cn,l1,l2=co(k,float(p)); W=np.arange(0,8,.01); f=(cn*(l1/(l1*l1+W[:,None]**2)+l2/(l2*l2+W[:,None]**2))).sum(1)-TAIL-1e-10
        D=2*(W+.01)*(abs(cn)*(l1/(l1*l1+W[:,None]**2)**2+l2/(l2*l2+W[:,None]**2)**2)).sum(1)*1.0001+1e-8; low=f-.01*D; assert low.min()>0
        V.append((np.exp(-W*W/2)/low).sum()*.01*(1+1e-9)+((k+1.5+float(p))**2+100)**1.5*1e-11)
    np.save('Vk_second.npy',np.array([50.,50.]+V)); print(f'  a: k=3..60 positive on [0,8]; V_3 {V[0]:.2f}, V_60 {V[-1]:.0f} [{time.time()-t0:.0f} s]')
def E(x):                                    # E(1,e^-x)
    if x==0: return C
    s=iv.exp(-x); A=iv.mpf(1); B=(1-s)/(1+s); S=(1-B*B)/2; w=1
    for _ in range(9): Dd=(A-B)/2; A,B=(A+B)/2,iv.sqrt(A*B); S+=w*Dd*Dd; w*=2
    assert abs(A-B).b<mpf('1e-14'); return (1+s)*(1-S-iv.mpf([0,'1e-22']))/iv.mpf([min(A.a,B.a),max(A.b,B.b)])
if 'c' in parts:
    def cells(c0,m,pp,rem,rem2,al,eps,ts,name):
        # node values; -E.. and -al t^2 are concave, everything else has the bounded second derivative rem2(t0,t1)
        old=None; worst=iv.mpf(9)
        for i,tt in enumerate(ts):
            x=iv.mpf(tt); b=c0*cosh(R(m)*x)-E(x)*iv.exp(x/2)*cosh(R(pp)*x)+eps-(al*x*x if tt<=mpf('0.1') else al/100); v=[b-z for z in rem(x)]
            if old is not None:
                t_=ts[i-1]; h=x-iv.mpf(t_); loss=(h*h/8*(c0*R(m)**2*cosh(R(m)*x)+rem2(iv.mpf(t_),x))).b
                worst=min(worst,min(min(u.a,w_.a) for u,w_ in zip(old,v))-loss).a; assert worst>0,(name,tt)
            old=v
        print(f'  c: {name}: holds on [0,6], {len(ts)-1} cells, least margin {float(worst.a):.2e} [{time.time()-t0:.0f} s]',flush=True)
    def grid(h0,r): 
        t=[mpf(0)]
        while t[-1]<mpf('0.1'): t.append(min(t[-1]+max(mpf(h0),t[-1]*mpf(r)),mpf('0.1')))
        while t[-1]<6: t.append(t[-1]+mpf('0.004'))
        return t
    l=R(F('0.196')); cells(R(F('1.2733')),F(2),F(3,2),lambda x:[l*(cosh(x)-iv.exp(-x*x/4))],lambda a,b:l/2,iv.mpf(0),iv.mpf(0),grid('0.0003','0.015'),'Theorem 2, (12)')
    r1,r2=R(g/2),R(g/2-1); mi=[(R(a),R(b),R(c)) for a,b,c in zip(mu,m1,m2)]
    def rem(x):
        e=[iv.exp(-a*x*x) for a,_,_ in mi]; n1=R(lam1)*cosh(r1*x)-sum(b*z for (_,b,_),z in zip(mi,e)); n2=cosh(r2*x)/4-sum(c*z for (_,_,c),z in zip(mi,e)); return [n1+n2,n1-n2,-n1+n2,-n1-n2]
    def rem2(a,b):
        s=abs(R(lam1))*r1**2*cosh(r1*b)+r2**2*cosh(r2*b)/4
        for m_,b_,c_ in mi:
            z=m_*a*a; s+=(abs(b_)+abs(c_))*(2*m_*(2*z-1)*iv.exp(-z) if z.a>2 else 2*m_)
        return s
    cells(C,M,p,rem,rem2,R(F(1,10)),R(F('1.5e-8')),grid('0.000005','0.012'),'inequality (15)')
if 'd' in parts:
    eps,A=R(F('1.5e-8')),R(F('1.5e-7')); e0,beta,x,uu,ep,tm,ts=[F(z) for z in ('0.021','5.4','0.373','0.835','0.42','0.001','0.0025')]
    KM=200000; Vk=np.load('Vk_second.npy'); sg=lambda lo:lo if lo else None
    ed=list(range(1,61))+[61]
    while ed[-1]<KM+1: ed.append(min(KM+1,max(ed[-1]+1,int(ed[-1]*1.003))))
    B=[(ed[i],ed[i+1]-1) for i in range(len(ed)-1)]        # blocks lo..hi
    d=lambda k:8/pi/(4*k*k-1); d1=d(1); x1=R((F(121,2)-p)/2); al=R(F(3,2)*p*F('0.65'))*(1/x1**2+1/x1); ic=1/iv.cos(al)
    fam=[]
    for a_,s0 in ((F(2,5),F('0.03')),(F(2,5),F('0.06')),(F(2,5),F('0.12')),(F(3,5),F('0.03'))):
        T=[]
        for lo,hi in B:
            if hi<=60: T.append((iv.mpf(float(Vk[hi-1])),100*A)); continue
            s=R(s0)*iv.exp(-R(a_)*iv.log(iv.mpf(hi)/61)); K=hi+R(F(3,2)+p); u=1/s**2; T.append((s*iv.sqrt(pi)*iv.exp(iv.log(K**4+K*K*u+3*u*u/4)*3/4)*ic/2,A*(100 if (u/2).b<100 else u/2)))
        fam.append(T)
    small=lambda z:min(z,key=lambda q:q.b)
    def Rs(f): return small([iv.sqrt(eps*sum((hi-lo+1)*v*w*w for (lo,hi),(v,_),w in zip(B,T,f)))+sum((hi-lo+1)*l*w for (lo,hi),(_,l),w in zip(B,T,f)) for T in fam])
    def Rd(f): return small([2*eps*max((v*w for (v,_),w in zip(T,f)),key=lambda q:q.b)+2*sum((hi-lo+1)*l*l*w for (lo,hi),(_,l),w in zip(B,T,f)) for T in fam])
    rho=Rs([iv.mpf(1)/lo**2 for lo,_ in B])+iv.mpf(1)/KM; errd=Rs([d(lo) for lo,_ in B])+4/pi/(2*KM+1); mom=[iv.sqrt(eps*float(v))+100*A for v in Vk]
    sA=iv.sqrt(A); E0=R(e0); ex=iv.exp(R(M*e0)); om=(ex-1)/E0*sA+A/E0**2; S=1/(1-om)
    sup=lambda f,r,m:small([f+r+m*om,ex*(f+r)])*S; dbl=lambda f,r,m:small([f+r+m*(2*om+om**2),ex*ex*(f+r)])*S*S
    q2=(mom[1]+om)*S; dm=iv.exp(E0/2)*sA/2*ex*S; mb=1-dm; es=small([iv.mpf(max((iv.exp(E0/2)/mb-1).b,(1-iv.exp(-E0/2)/(1+dm)).b))]); hs=1/(1-es)
    mm=iv.exp(E0)*ex*S*A/4/mb**2; rB=iv.sqrt(2*mm); z0=1+(es*hs)**2; H0=4*(1+es)/C; b_,X,EP=R(beta),R(x),R(ep); kap=1/iv.sin(R(uu)); y0=2*(1+EP); assert (y0-2*kap).a>0
    pc=[l.split() for l in open('poisson_certificate.txt')]; need=[2*es*hs,2*R(tm)*hs,2*R(ts)*hs,4*es*hs]; mj=[]; kl=F(int(float(kap.a)*10**12),10**12); assert R(kl).b<=kap.b
    for i,nd in enumerate(need):
        D=F(pc[3*i][0]); assert R(D).a>=nd.b; a0=F(pc[3*i][1]); r=[1-F(z) for z in pc[3*i+1]]; w=[F(z) for z in pc[3*i+2]]
        N=[F(0)]+[F(round(float(D)*3e-3*(1.0015**j)*1e9),10**9) for j in range(20000) if float(D)*3e-3*1.0015**j<2]+[F(2)]
        Y0=2*(1+ep)
        for n0,n1 in zip(N,N[1:]):                      # both sides decrease in N : majorant at n1 against function at n0, squared
            P=a0+sum(q*(1-z*z)/((1-z)**2+z*n1*n1) for q,z in zip(w,r)); top=(Y0-kl*n0)*D; assert P>0 and P*P*(D*D+4*n0*n0)>=top*top,(i,float(n0))
        fk=[2*sum(R(q)*iv.exp(lo*iv.log(R(z))) for q,z in zip(w,r)) for lo,_ in B]; tail=2*sum(R(q)*iv.exp((KM+1)*iv.log(R(z)))/R(1-z) for q,z in zip(w,r))
        mj.append((R(a0+sum(w)),Rs(fk)+tail,Rd(fk)+tail)); print(f'  d: majorant {i+1} proved on {len(N)-1} cells [{time.time()-t0:.0f} s]',flush=True)
    U=[sup(a,b,y0) for a,b,_ in mj]; W=[dbl(a,b,y0) for a,_,b in mj]
    epsY=(b_*es+H0*(U[0]+U[2]+y0*mm/R(ts)**2))*hs; em=(b_*iv.sqrt(mm)+2*H0*(W[1]+iv.sqrt(mm)/R(tm)*U[1]))*hs
    ph=2*R(uu); A1=4*(1-iv.cos(R(uu))); A2=2*ph-2*iv.sin(ph)
    Y=iv.sqrt(dbl((4*ph-4*kap*A1+kap**2*A2)/pi,rho*(8*kap+4*ph*kap*(kap+1))/pi,4)+em*sup(4*(2*ph-kap*A1)/pi,rho*(16*kap+4*kap*ph)/pi,8)+4*em*EP)
    J=(dbl((4*ph-(2*kap+2*d1)*A1+kap*d1*A2)/pi,rho*(8*kap+2*ph*(2*kap*d1+kap+d1))/pi,4)+2*em*sup(2-d1*C,d1*errd,2))/C**2
    n=24; Q=[iv.mpf(1)]+[(z+om)*S for z in mom[:2*n]]; v=[mpf(1)/j**mpf('1.2') for j in range(2,n+1)]
    for _ in range(60): v=[sum(mpf((iv.sqrt(d(j)*d(k))*(Q[abs(j-k)]+Q[j+k])/2).b)*v[k-2] for k in range(2,n+1)) for j in range(2,n+1)] if _<3 else v
    lam=iv.mpf(max((sum(iv.sqrt(d(j)*d(k))*(Q[abs(j-k)]+Q[j+k])/2*v[k-2] for k in range(2,n+1))/v[j-2]).b for j in range(2,n+1)))+4/pi/(2*n+1)
    rq=iv.sqrt(1+q2); cG=-1+X+z0*J; cB=-C/2-b_*C/2+(b_-1)*d1*(1+q2)/4+z0*d1/C*rq*Y+b_**2*lam/(8*X)+z0*kap+(b_+2)*d1*rB
    s=iv.exp(-E0)/mb**2; gain=C-E(-iv.log(s)); CC=2*(1+es)*hs+(s+(1+es)**2)*hs**2+C
    loss=(errd+C*om)*S+2*iv.sqrt(mm)+mm+b_*C*(1+es)*iv.sqrt(mm)+rB*(2*z0*(1+es)/C*Y+H0/2*CC*iv.sqrt(y0*W[3]))+rB*((b_+2)*d1*rq/2+2*z0*d1/C*Y)
    go=C-E(E0); out=(errd+C*om+iv.exp(E0)*sA*ex+R(F('1.85'))*A/E0**2)*S
    up=lambda z:float(z.b)
    print(f'  d: eps_Y {up(epsY):.4f} < 0.42; lam {up(lam):.4f}; cG {up(cG):.4f}; cB {up(cB):.4f}; inside gain {float(gain.a):.5f} > {up(loss):.5f}; outside {float(go.a):.5f} > {up(out):.5f}')
    assert epsY.b<R(ep).a and cG.b<0 and cB.b<0 and loss.b<gain.a and out.b<go.a
print('SECOND CHECK PASSED:',' '.join(parts),f'[{time.time()-t0:.0f} s]')
