"""Check both by-parts rules of 8.8 by numerical derivatives, zeros of the argument included.

Run with mpmath: python rubi-extension/polylogarithms/check_by_parts.py
"""
import random
from mpmath import mp,mpf,mpc,log,polylog,diff
mp.dps=30; random.seed(5); I=mpc(0,1)
n=0;worst=0;zero=0
def li2(w): return polylog(2,w)
while n<400:
    cx=n%2; r=lambda:mpf(random.randint(-20,20))/10+(I*mpf(random.randint(-20,20))/10 if cx else 0)
    a,b,c,a2,b2,c2,x,d,e=[r() for _ in range(9)]
    if n%5==0: a=-(b*x+c*x*x)
    P=lambda t:a+b*t+c*t*t
    Q=lambda t:a2+b2*t+c2*t*t
    if abs(Q(x))<.2: continue
    u=lambda t:P(t)/Q(t)
    w=mpc(u(x))
    if abs(w.imag)<1e-2 and w.real>.98: continue
    m=random.choice((-4,-3,-2,0,1,2,3))
    if abs(e)<.2 or abs(d+e*x)<.2: continue
    z=abs(w)<1e-20; zero+=z
    du=((b+2*c*x)*Q(x)-P(x)*(b2+2*c2*x))/Q(x)**2
    quo=-1 if z else log(1-w)/w
    h=mpf(10)**-10
    for pre,rest,want in ((lambda t:t,x*du*quo,li2(w)),(lambda t:(d+e*t)**(m+1)/(e*(m+1)),(d+e*x)**(m+1)*du*quo/(e*(m+1)),(d+e*x)**m*li2(w))):
        F=lambda t:pre(t)*li2(u(t))
        got=(F(x+h)-F(x-h))/(2*h)+rest
        worst=max(worst,abs(got-want)/(1+abs(want)))
    n+=1
print(n,'samples,',zero,'at a zero of u, worst',mp.nstr(worst,3))
assert zero and worst < 1e-12
