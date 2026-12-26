"""Independent finite-window computation for the two smoothness classes.
Use only sampled kernel eigenvalues. The contour bound holds for the finite matrix
in exact arithmetic. It does not bound Nyström or rounding errors.
"""
import csv
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre
from scipy.optimize import brentq
HERE=Path(__file__).resolve().parent
XMIN=1.e-3

def run(n,save=False):
    u,w=roots_legendre(n)
    t=10.**(-np.arange(6)[:,None]-(u+1)/2)
    t=t.ravel()
    weight=np.tile(w*np.log(10)/2,6)*2*t*t
    h=np.abs(u[:,None]-u)/2
    W=np.sqrt(w[:,None]*w)/2
    rows=[]
    spec=[]
    bound=0.
    for z,weight_z in zip(t,weight):
        a=z*h
        kernels=np.stack([np.exp(-a*a/2),(1+a)*np.exp(-a)])*W*z
        for sign,lam in zip((1.,-1.),np.linalg.eigvalsh(kernels)):
            assert lam.min()>-1e-13
            lam=np.maximum(lam,0.)[::-1]
            spec.append((sign*weight_z,lam))
            # Shift the inversion contour to -r. Pick a shift away from poles.
            shifts=np.linspace(1.e5,2.e5,17)
            dist=np.abs(1.-shifts[:,None]*lam)
            k=dist.min(axis=1).argmax()
            r=shifts[k]
            assert dist[k].min()>1e-6
            rem=np.exp(-r*XMIN-np.log(dist[k,1:]).sum())/(2*np.sqrt(r*lam[0]*dist[k,0]))
            bound+=rem*weight_z
            for j in np.flatnonzero(lam>1/r):
                c=sign*weight_z/np.prod(1-np.delete(lam,j)/lam[j])
                rows.append((c,lam[j]))
    coeff,eig=np.array(rows).T
    weights,A=zip(*spec)
    weights=np.array(weights)
    A=np.array(A)
    def M(x):
        # M_M - M_G = integrated tail of G minus tail of M.
        return np.exp(-x/eig)@coeff
    def F(s):
        return -weights@np.exp(-np.log1p(A*s).sum(axis=1))
    r1=brentq(M,XMIN,.1,xtol=1e-13)
    r2=brentq(M,.1,2.,xtol=1e-13)
    r3=brentq(F,100.,1000.)
    print(n,'M roots',r1,r2,'F root',r3,'contour bound',bound)
    assert bound<1e-30
    if save:
        with (HERE/'curves.csv').open('w',newline='') as f:
            wr=csv.writer(f)
            wr.writerow('x delta_M2_over_x s s_4thirds_delta_F2'.split())
            for x,s in zip(np.geomspace(XMIN,4.,215),np.geomspace(1.,1.e6,215)):
                wr.writerow((x,M(x)/x,s,s**(4./3.)*F(s)))
    return [n,r1,r2,r3,bound,M(.001),M(.1),M(2.),F(100.),F(1000.)]

if __name__=='__main__':
    out=[run(n,n==112) for n in (48,80,112)]
    print(out[-1])
    assert max(abs(np.array(out[-1][1:4])/np.array(out[-2][1:4])-1))<5e-6
    with (HERE/'crossing.csv').open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow('nodes root_x1 root_x2 root_s contour_bound Mdiff_0.001 Mdiff_0.1 Mdiff_2 Fdiff_100 Fdiff_1000'.split())
        wr.writerows(out)
