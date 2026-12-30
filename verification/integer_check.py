"""Third program: inequalities (12) and (15) of the paper in exact integer arithmetic.
Nothing but Python integers enters a decision: a real number x is enclosed by integers lo <= x*S <= hi with S = 10^40, and every
operation rounds lo down and hi up.  The certificate numbers and all grid points are decimals, so they are exact.
No derivative and no convexity is used.  On a cell [a,b] each term of the inequality is monotone in t >= 0, so its worst value is
taken at a or at b.  The term with E is increasing because
   E(e^-t) e^(t/2) = mean over phi of sqrt(2 cosh t - 2 cos phi).
Cells are made shorter until the inequality holds on the whole cell.  Usage: python -I -B integer_check.py [12] [15]"""
import sys,os
from math import isqrt
from fractions import Fraction as F
S=10**40
fl=lambda a,b:a//b
ce=lambda a,b:-((-a)//b)
def num(q): q=F(q); return fl(q.numerator*S,q.denominator),ce(q.numerator*S,q.denominator)
def mul(a,b):                                              # nonnegative numbers only
    assert a[0]>=0 and b[0]>=0; return fl(a[0]*b[0],S),ce(a[1]*b[1],S)
def div(a,b): assert a[0]>=0 and b[0]>0; return fl(a[0]*S,b[1]),ce(a[1]*S,b[0])
add=lambda a,b:(a[0]+b[0],a[1]+b[1])
sub=lambda a,b:(a[0]-b[1],a[1]-b[0])
half=lambda a:(fl(a[0],2),ce(a[1],2))
root=lambda a:(isqrt(max(a[0],0)*S),isqrt(a[1]*S)+1)
ONE=(S,S)
def expo(q):
    """exp of a rational q >= 0: Taylor polynomial of degree 20 at q/2^m <= 1/64, then m squarings"""
    q=F(q); m=0
    if q==0: return ONE
    while q>F(2**m,64): m+=1
    x=num(q/2**m); t=ONE; s=ONE
    for j in range(1,21): t=mul(t,x); t=(fl(t[0],j),ce(t[1],j)); s=add(s,t)
    s=(s[0],s[1]+2)                                        # rest < 2 (1/64)^21/21! < 10^-56
    for _ in range(m): s=mul(s,s)
    return s
def arctan_inverse(n):                                     # alternating series; stops when a term is below 1/S
    lo=hi=0; j=0
    while True:
        d=(2*j+1)*n**(2*j+1); a,b=fl(S,d),ce(S,d)
        if j%2==0: lo+=a; hi+=b
        else: lo-=b; hi-=a
        if a==0: return lo-1,hi+1
        j+=1
u,v=arctan_inverse(5),arctan_inverse(239); PI=(16*u[0]-4*v[1],16*u[1]-4*v[0]); C=div((4*S,4*S),PI)      # Machin's formula
def cosh(e): return half(add(e,div(ONE,e)))                # from e = exp(x)
def mean_root(e):
    """E(e^-t) e^(t/2) = (4/pi) cosh(t/2) EE, e = exp(t/2), EE = complete elliptic integral with complementary modulus tanh(t/2)
    = (pi/2)/agm(1,k') * (1 - sum 2^(n-1) c_n^2), c_0^2 = 1-k'^2, c_n = (a_{n-1}-b_{n-1})/2"""
    q=mul(e,e)
    if q==ONE: return C
    k=div(sub(q,ONE),add(q,ONE)); k=(max(k[0],1),k[1]); a,b=ONE,k; s=half(sub(ONE,mul(k,k))); w=1
    for _ in range(14):
        d=half(sub(a,b)); d=(max(d[0],0),max(d[1],0)); d=mul(d,d); s=add(s,(w*d[0],w*d[1])); w*=2; a,b=half(add(a,b)),root(mul(a,b))
    gap=max(a[1],b[1])-min(a[0],b[0]); assert gap*w<S//10**12; rest=ce(w*gap*gap,S)+1      # c_{n+1} <= c_n/2, so the later terms at least halve
    m=(min(a[0],b[0]),max(a[1],b[1])); bracket=(S-s[1]-rest,S-s[0]); K=div(half(PI),m)
    return mul(mul(C,cosh(e)),mul(K,bracket))
def run(name,point,cell,end,h):
    """point(t): dictionary of enclosures; cell(A,B): lower bound (integer) of left side minus right side on [a,b]"""
    a=F(0); A=point(a); n=0; least=None
    while a<end:
        b=min(a+h,end); B=point(b); x=cell(A,B)
        if x>0:
            y=cell(B,B); n+=1
            if least is None or y<least[0]: least=(y,b)
            a,A=b,B
            if 2*x>y: h=min(h*5/4,F(1,20)); h=F(int(h*10**12)+1,10**12)
        else: h=F(int(h*10**12)//2,10**12); assert h>F(1,10**11),('FAILED',name,float(a))
    print(f'{name}: PROVED on [0,{float(end):g}] with {n} cells; least value at the end of a cell {least[0]/S:.4e} at t = {float(least[1]):.3e}',flush=True)
def part12():
    c1,l=num('1.2733'),num('0.196')
    def point(t): return dict(c2=cosh(expo(2*t)),u=mul(mean_root(expo(t/2)),cosh(expo(3*t/2))),c=cosh(expo(t)),g=div(ONE,expo(t*t/4)))
    # 1.2733 cosh 2t - E... - 0.196 cosh t + 0.196 exp(-t^2/4)
    run('(12)',point,lambda A,B:mul(c1,A['c2'])[0]-B['u'][1]-mul(l,B['c'])[1]+mul(l,B['g'])[0],F(6),F(1,1000))
def part15():
    rows=[r.split() for r in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'pair_certificate.txt'))]
    assert rows[0]==['3.8','0.1','0.02']; g=F('3.8'); p=(1+g)/2; M=1+g/2; gam=[F(z) for z in rows[1]]; m1=[F(z) for z in rows[2]]; m2=[F(z) for z in rows[3]]
    assert sum(m2)==F(1,4); L=sum(m1); signs=[(x,y) for x in (1,-1) for y in (1,-1)]; eps=num('1.5e-8')[0]; tenth=num('0.1')
    # -(x Z_1 + y Z_2) = -x L cosh(1.9t) - (y/4) cosh(0.9t) + sum (x m1+y m2) exp(-gam t^2)
    co=[(-x*L,-y*F(1,4),[x*a+y*b for a,b in zip(m1,m2)]) for x,y in signs]
    ab=[(num(abs(q)),num(abs(r)),[num(abs(z)) for z in w]) for q,r,w in co]
    def point(t): return dict(cM=mul(C,cosh(expo(M*t))),u=mul(mean_root(expo(t/2)),cosh(expo(p*t))),q=num(min(t*t,F(1,100))),
                              c1=cosh(expo(g/2*t)),c2=cosh(expo((g/2-1)*t)),G=[div(ONE,expo(z*t*t)) for z in gam])
    def cell(A,B):
        base=A['cM'][0]-B['u'][1]-mul(tenth,B['q'])[1]+eps; out=None
        for (q,r,w),(aq,ar,aw) in zip(co,ab):
            v=base+(mul(aq,A['c1'])[0] if q>0 else -mul(aq,B['c1'])[1])+(mul(ar,A['c2'])[0] if r>0 else -mul(ar,B['c2'])[1])
            for z,az,ga,gb in zip(w,aw,A['G'],B['G']): v+=mul(az,gb)[0] if z>0 else -mul(az,ga)[1]
            out=v if out is None else min(out,v)
        return out
    run('(15)',point,cell,F(6),F(1,10**6))
if __name__=='__main__':
    parts=sys.argv[1:] or ['12','15']
    if '12' in parts: part12()
    if '15' in parts: part15()
    print('INTEGER CHECK PASSED:',' '.join(parts))
