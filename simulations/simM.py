"""Numerical check of Section 10: N_m for n = 4096, m = n/2, 2*10^5 orderings each of Z_4096 and (Z_2)^12
(seed 5), and a quadrature check of the kernel K. Needs NumPy and SciPy."""
import numpy as np, sys
from scipy import integrate
n=4096; m=n//2; a=m/n; q=1-1/n; rng=np.random.default_rng(5)
def run(kind, S=200000, b=500):
    out=[]
    for _ in range(S//b):
        perm=np.argsort(rng.random((b,n)),axis=1)[:, :m]
        s = np.bitwise_xor.accumulate(perm,axis=1) if kind=="elem" else np.cumsum(perm,axis=1)%n
        s.sort(axis=1); out.append(1+(np.diff(s,axis=1)!=0).sum(axis=1))
    return np.concatenate(out)
cm=n*(1-q**m); Vocc=n*q**m+n*(n-1)*(1-2/n)**m-n**2*q**(2*m)
print("sigma_a^2 n", (np.exp(-a)-(1+a)*np.exp(-2*a))*n, "Vocc", Vocc)
for kind,t in [("cyc",2),("elem",n)]:
    N=run(kind); se=N.std()/np.sqrt(N.size)
    print(kind, "mean-c_m", N.mean()-cm, "+-", se, "pred", a*np.exp(-a)*(t-1)/(n-1), "Var", N.var(), "+-", N.var()*np.sqrt(2/N.size))
al,be=0.4,0.9
f=lambda s: np.exp(-(al-s))*np.exp(-(be-s))*np.exp(-s)*(1-np.exp(-s))
print("K check", integrate.quad(f,0,min(al,be))[0], np.exp(-al-be)*(np.exp(min(al,be))-1-min(al,be)))
