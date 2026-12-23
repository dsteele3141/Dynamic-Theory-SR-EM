# Is relativistic drag dp/dt = -k*gam*v variational if the kinetic term may change? L = exp(k t/m) * (-m c^2 phi)
import sympy as sp
t,m,c,k=sp.symbols('t m c k',positive=True)
v=sp.symbols('v1:4',real=True);a=sp.symbols('a1:4',real=True)
phi=sp.sqrt(1-sum(x*x for x in v)/c**2)
L=sp.exp(k*t/m)*(-m*c**2*phi)
D=lambda G: sp.diff(G,t)+sum(sp.diff(G,v[i])*a[i] for i in range(3))
pt={t:0.7,m:1.3,c:2.0,k:0.4,v[0]:.5,v[1]:-.3,v[2]:.8,a[0]:.2,a[1]:.9,a[2]:-.6}
for i in range(3):
    el=D(sp.diff(L,v[i]))                       # dL/dx = 0
    dp=D(m*v[i]/phi); f=-k*v[i]/phi
    r=sp.simplify(el-sp.exp(k*t/m)*(dp-f)); print(i, r, float((dp-f).subs(pt)))
