"""How large may the allowance eps_0 of (15) be?  Runs Sections 6 to 8 with eps_0 and A both multiplied by a factor, all other parameters
unchanged.  Then plain minima of the curves in Figure 2 (left).  Not part of the proof.  Needs Vk_upper.npy (written by prove.py).
Usage: python -I -B how_large_eps.py [factors]; without argument 1.4 and 1.6"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import part2,numpy as np
from fractions import Fraction as F
for f in sys.argv[1:] or ['1.4','1.6']:
    part2.EPS=F('1.5e-8')*F(f); part2.A=F('1.5e-7')*F(f)
    try: part2.run(); print('factor',f,': all conditions hold')
    except AssertionError: print('factor',f,': at least one condition fails')
an=np.ones(6000)
for i in range(1,6000): an[i]=an[i-1]*(i-1.5)/i
n=np.arange(5900); g,a,b=[np.array(l.split(),float) for l in open('pair_certificate.txt')][1:]
def T(k,p,x): c=-2*an[:5900]*an[k:5900+k]; l=k-.5+2*n-p; m=k-.5+2*n+p; return (c*(l/(l*l+x*x)+m/(m*m+x*x))).sum()
fs=[('(11)',2.46,lambda x:T(1,1.5,x)+.392*np.sqrt(np.pi)*np.exp(-x*x))]
fs+=[(f'(13) k={k}',60,lambda x,k=k,m=m:T(k,2.4,x)+(m*np.sqrt(np.pi/g)*np.exp(-x*x/4/g)).sum()-.02*np.sqrt(np.pi)*np.exp(-x*x/4)) for k,m in((1,a),(2,b))]
for name,hi,f in fs:
    w=np.linspace(1e-6,hi,4000); v=(1+w)**3*np.array([f(x) for x in w]); print(f'{name}: least (1+w)^3 * (left side minus right side) = {v.min():.5f} at w = {w[v.argmin()]:.3f}')
