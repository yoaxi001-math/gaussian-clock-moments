"""Test the fixed threshold moment by Bromwich inversion, d=2, n=1.
The determinant is evaluated at complex shifts by eliminating the polynomial
modes exactly in a finite Legendre basis. The only kernel approximation
before truncation is dropping -t^2 r^2 log(1+t^2 r^2) from R(tr), with
|r| <= 1; this is bounded by t^4. See integer_review.md for error caveats.
"""
from math import comb, gamma, pi
import csv
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre
from scipy.integrate import quad
from integer_constant import legendre_kernel


def mellin(eigen,S,r):
    def finite(y):
        left=np.expm1(-np.sum(np.log1p(y*eigen)))
        right=np.exp(-np.sum(np.log1p(eigen/y)))
        return left*y**(r-1)+right*y**(-1-r)
    hi=quad(finite,0.,1.,epsabs=1.e-10,epsrel=1.e-10)[0]
    lo=np.log(S/9) if r==0 else 1/r-pi*(S/9)**(-r)/np.sin(pi*r)
    return hi+lo


def run(order, panels, depth, high, c, start, count):
    h=legendre_kernel(order)
    a,u=np.linalg.eigh(h[2::2,2::2])
    b,v=np.linalg.eigh(h[3::2,3::2])
    assert min(min(a),min(b))>0
    i2=np.arange(2,order+2,2)
    i3=np.arange(3,order+2,2)
    row0=h[0,i2]@u
    row1=h[1,i3]@v
    slopes=u[0,:]/(3*np.sqrt(5))
    nodes,weights=roots_legendre(panels)
    edges=np.linspace(-depth,high,1+(depth+high)//2)
    dw=np.diff(edges)[:,None]/2
    w=(edges[:-1,None]+dw*(1+nodes)).flatten()
    wt=(dw*weights).flatten()
    y=np.exp(w)
    k=np.arange(start+count+1)
    coeff=np.ones_like(k,dtype=float)
    coeff[0]=0.5
    pmf=np.array([comb(count,j)*2.**(-count) for j in range(count+1)])
    coeff[start:]=np.cumsum(pmf[::-1])[::-1]
    coeff[1::2]*=-1
    q=np.r_[1.,c+1j*pi*k]
    shifts=q[None,:]*y[:,None]
    inv=np.ones(shifts.shape,dtype=complex)
    corrections=np.zeros((4,*inv.shape),dtype=complex)
    # The even row has two pieces, row0 + log(t)*slopes; the odd row is fixed.
    for eigen,off,slope in zip(a,row0,slopes):
        tmp=1./(1.+shifts*eigen)
        inv*=tmp
        f=shifts*tmp
        corrections[0]+=off**2*f
        corrections[1]+=2*off*slope*f
        corrections[2]+=slope**2*f
    for eigen,off in zip(b,row1):
        tmp=1./(1.+shifts*eigen)
        inv*=tmp
        corrections[3]+=off**2*shifts*tmp
    results=[]
    for S in (100.,1e3,1e4,1e5,1e6,1e7,1e8):
        L=np.log(S)
        lt=(w[:,None]-S)/3
        t2=np.exp(2*lt)
        even=h[0,0]+lt/3-(corrections[0]+lt*(corrections[1]+lt*corrections[2]))
        odd=h[1,1]-lt/3-corrections[3]
        scaled=inv/((1+shifts*odd)*(q[None,:]*(1+t2*even)+t2/y[:,None]))
        # scaled=(t/x)/D(q/x,t). Integrate the time variable before inversion.
        for r in (-.25,-1/L,0.,1/L,.25):
            delta=r*L
            phi=-np.expm1(-delta)/delta if delta else 1.
            integrals=(wt*S*y*np.exp(w*r)/9)@scaled
            normF=integrals[0].real
            # Euler-accelerated Fourier series on the Bromwich line Re q=c.
            normM=gamma(3+r)*np.exp(c)*(coeff@(integrals[1:]/q[1:]).real)
            endpoint=np.log(1/9)*np.expm1(-delta)
            pred=mellin(np.r_[a,b],S,r)
            results.append([S,delta,4+3*r,normF,normM,
                            normF-L*phi-endpoint,normM-L*phi-endpoint,
                            pred,normF-pred,normM-pred])
    return np.array(results)


if __name__=='__main__':
    coarse=run(320,10,74,10,10.,25,26)
    fine=run(640,14,86,12,12.,32,32)
    print('largest changes of F and M',np.max(abs(coarse[:,3:5]-fine[:,3:5]),axis=0))
    print('fixed order',fine[fine[:,1]==0])
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow(('log_s delta p normalized_F normalized_M residual_F residual_M '
                     'Mellin_prediction F_minus_Mellin M_minus_Mellin').split())
        wr.writerows(fine)
    assert np.max(abs(coarse[:,3:5]-fine[:,3:5]))<.002
    assert np.max(abs(fine[(fine[:,1]==0)&(fine[:,0]==1e8),5:7]+.374))<.0003
