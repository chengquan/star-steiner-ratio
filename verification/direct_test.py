"""Direct tests of the two inequalities used in the proof, on explicit finite sets (no Fourier series, no bounds)."""
import numpy as np
c=4/np.pi; g=3.8; p=(1+g)/2; m=1+g/2; al=.1; EPS=1.5e-8; rng=np.random.default_rng(3)
# --- Section 5, first inequality: sum over pairs of xi xi' [rule excess + al*min(t^2,.01) - EPS] <= 0 when sum q rho e = 0
worst=-9; cnt=0
for it in range(6000):
    n=rng.integers(3,60); th=(2*np.pi*np.arange(n)/n+rng.normal(size=n)*rng.choice([0,.01,.1])) if it%2 else rng.random(n)*2*np.pi
    kk=rng.integers(1,9); amp=rng.choice([1e-4,1e-3,.01,.1,.5,1.5]); lt=amp*(np.sign(np.sin(kk*th+rng.random()*6)) if it%3==0 else rng.normal(size=n)); rho=np.exp(lt); q=np.exp(rng.normal(size=n)*rng.choice([0,.2,1]))
    if it%5==0: th=np.r_[th,th]; rho=np.r_[rho,rho*np.exp(-amp)]; q=np.r_[q,q*rng.random()]
    b=(q*rho*np.exp(1j*th)).sum()                         # restore the hub condition with one or two extra sites
    if abs(b)>1e-15:
        r0=np.exp(np.log(rho).mean()); th=np.r_[th,np.angle(-b)]; rho=np.r_[rho,r0]; q=np.r_[q,abs(b)/r0]
    z=rho*np.exp(1j*th); D=abs(z[:,None]-z); xi=rho**m*q; xi/=xi.sum(); qn=xi/rho**m
    ex=(qn*rho**(1+g))@D@qn-c*(qn*rho**(2+g)).sum()*qn.sum()
    t=np.log(rho); T=np.minimum((t[:,None]-t)**2,.01); v=ex+al*xi@T@xi-EPS
    cnt+=1; worst=max(worst,v)
    if v>1e-14: print('VIOLATION',it,v,n)
print('Section 5: sets',cnt,'largest value of excess + al*spread - EPS:',worst)
# --- Section 7: J <= cG*G' + cB*B on thin, nearly even sets (hub condition restored)
beta,x,kap,ep=5.4,.373,1.349,.093
for n,amp,kk,mode in ((1500,1e-4,1,0),(1500,1e-4,2,0),(1500,3e-4,3,0),(1500,3e-4,40,0),(1500,2e-4,0,1),(1501,3e-4,750,0),(1500,2e-4,2,2),(1500,5e-4,5,2),(1600,1e-3,0,3)):
    th=2*np.pi*np.arange(n)/n; w=np.ones(n)
    s=amp*np.cos(kk*th) if mode==0 else amp*rng.normal(size=n) if mode==1 else amp*np.sign(np.cos(kk*th+.1)) if mode==2 else amp*np.repeat(rng.normal(size=n//8),8)
    if mode in(1,2): w=1+.02*np.cos(3*th)*amp/2e-4*.1
    sig=1+s
    for _ in range(60):   # small first harmonic of the masses restores sum q sigma^2 e = 0
        b=(w*sig**2*np.exp(1j*th)).sum()/n; w=w-2*(b*np.exp(-1j*th)).real
    q=w/w.sum(); sig=sig/(q@sig); st=sig-1; Z=sig**2*np.exp(1j*th); r=abs(Z[:,None]-Z); N=2*abs(np.sin((th[:,None]-th)/2))
    Dl=sig[:,None]-sig; D=Dl*(sig[:,None]+sig); u=sig[:,None]*sig; e=D*D/(r+u*N+1e-300); y=np.maximum(2*(1+ep)-kap*N,0)
    with np.errstate(divide='ignore',invalid='ignore'): h=np.where(Dl!=0,2*y*e/(c*Dl),0.)
    eta=h@q; W=1+(beta*st+eta)/sig; delta=r@q-c*sig**2; J=(W*delta)@q
    d1=8/3/np.pi; G1=q*sig@(c-N-d1*np.cos(th[:,None]-th))@(q*sig); B=q@(Dl*Dl)@q
    eps_=((beta*st+eta)/sig).max(); print(f'n {n} amp {amp} k {kk} mode {mode}: J {J:.3e}  G* {G1:.3e}  B {B:.3e}  J/(G*+B) {J/(G1+B):.3f}  largest eps_Y {eps_:.3f}')
