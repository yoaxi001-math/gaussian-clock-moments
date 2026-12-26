"""Independent checks for d=2, T=1, p=2 crossings and B constants.

The omitted-pole bound covers the clipped discrete matrix only, conditional on
its computed eigenvalues. No interval arithmetic or quadrature certificate.
"""
from pathlib import Path
from math import cosh, cos, factorial, log, exp
import csv
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import roots_legendre

ROOT = Path(__file__).resolve().parent

def integral_const(p):
    def integrand(v):
        if v <= 2:
            d_1 = sum(1.5 * 2.**(4*k) * v**(4*k-4)/factorial(4*k)
                      for k in range(2,16))
            gap = d_1/(1+d_1)
        else:
            gap = 1-(4*v**4/3)/(cosh(2*v)+cos(2*v)-2)
        return v**(p-5)*gap
    q = quad(integrand,0,40,points=(2,10),epsabs=1e-14,epsrel=1e-13)[0]
    return 12*p*(q + 40.**(p-4)/(4-p))

def prepare(raw, cutoff=1.e-5, xmin=.001):
    lam = np.maximum(raw[::-1], 0)
    a, b = lam[lam>=cutoff],lam[lam<cutoff]
    c = np.array([1/np.prod(1-np.delete(a,j)/x)
                  for j,x in enumerate(a)])
    coeff = c*np.array([exp(-np.log1p(-b/x).sum()) for x in a])
    if len(b)==0 or b[0]==0:
        return a,coeff,0.
    ibeta = min((a[-1]+b[0])/2, 1.2*cutoff) if len(a) else b[0]/.9
    logbound = (-xmin/ibeta - np.log1p(-b/ibeta).sum()
                + log(1 + np.abs(c).sum()))
    return a,coeff,exp(logbound)

def check(n, k):
    # Time quadrature t=z**2 on (0,1), 2t dt=4 z**3 dz.
    z, w = roots_legendre(n)
    z = .5*(1+z)
    u, v = roots_legendre(k)
    h = .5*np.abs(u[:,None]-u)
    ww = .5*np.sqrt(v[:,None]*v)
    rows, bound, noise = [],0.,0.
    for t, wt in zip(z*z, 2*w*z**3):
        r = t*h
        for sign,cov in ((1.,np.exp(-.5*r*r)),(-1.,(1+r)*np.exp(-r))):
            raw = np.linalg.eigvalsh(cov*t*ww)
            noise = max(noise, -raw[raw<0].sum())
            a,c,err = prepare(raw)
            bound += wt*err
            rows.extend(zip(1/a, sign*wt*c))
    reciprocal,coeff = np.array(rows).T
    def diff(x):
        return float(np.dot(coeff,np.exp(-x*reciprocal)))
    roots = [brentq(diff,lo,hi,xtol=1.e-14)
             for lo,hi in ((.001,.1),(.1,2.))]
    return [n,k,*[diff(x) for x in (.001,.1,2.)],*roots,bound,noise]

if __name__=='__main__':
    print('C_p',[(p,integral_const(p)) for p in (1,2,3)])
    with (ROOT/'crossing_check.csv').open('w',newline='',encoding='utf-8-sig') as fp:
        writer = csv.writer(fp)
        writer.writerow(['time_nodes','kernel_nodes','Mdiff_0.001','Mdiff_0.1',
                         'Mdiff_2','root1','root2','omitted_bound','neg_trace_max'])
        for n,k in [(48,40),(96,56),(144,80),(192,112),(240,144)]:
            row=check(n,k)
            writer.writerow(row)
            print(row,flush=True)
