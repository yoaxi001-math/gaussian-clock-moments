"""Reproducible asymmetric Gaussian-clock example, m=4,d=6.
Numerical transform and inversion use a three-mode trace surrogate for the short window.
They are diagnostic, not interval certification or exact simulation of the infinite field.
"""
from pathlib import Path
from math import comb
import csv
import numpy as np
from scipy.special import gamma, roots_legendre

alpha=3
m=4
a=1/12
p=6
eps=.08
beta=2/3
Q=4+1/3+eps/3
A=1+Q
period=2*np.pi/beta
z=m+eps+3j*beta*np.arange(2)
w=(z-1)/2
k=(p+z-alpha)/3
b=(1+gamma(A)/abs(gamma(A+1j*beta)))/2
rho=2e-4
# Target real Fourier coefficients for the threshold profile.
M=rho*np.array([1.,b])
F=M*gamma(A+1j*beta*np.arange(2))
base=2/(z*(z+1))
tail=2*(z-3)/(z+3)*base
D=p/3*a**(-k)*gamma(k)*gamma(alpha-k)/gamma(alpha)*(tail*k-base*(alpha-k))
C=F/D
xi=C*2**w/gamma(-w)
d1=1/(w-1)-2.5/w
d2=1.5/w-1/(w-1)
# f>=exp(-1/2)*(1/2)^1.5/Gamma(1.5)*u^(-2.5), u>=1
bound=abs(xi)@(1+2**2.5*abs(d1)+3**2.5*abs(d2))*gamma(1.5)*np.exp(.5)*2**1.5
assert bound<.5
assert max(abs(1/w+d1+d2))<5e-15
assert max(abs(1/(w-1)+1.5*d1+2.5*d2))<5e-15

def transfer(S,nodes=14,low=-9,high=23,c=12,terms=32):
    # Two dominant modes t-at^3 and at^3. For M the shifts on modes one,
    # two and all remaining modes are retained. Replace the residual spectrum
    # by one atom of its full trace, preserving positivity and normalization.
    x,wg=roots_legendre(nodes)
    v=(np.arange(low,high)[:,None]+(1+x)/2).reshape(-1)
    wt=np.tile(wg/2,high-low)
    lt=v-S/3
    t=np.exp(lt)
    # Independent projection of lag increments on the first two polynomials.
    x,wh=roots_legendre(56)
    h=((1+x)/2)**3
    wh=wh*3*((1+x)/2)**2
    lag=h**3/3+((np.exp(lt[:,None]*(z-4))*C)@(h[None,:]**(z[:,None]-1))).real
    e0=lag@(wh*(1-h))
    e1=lag@(wh*(1-3*h+2*h**3))
    et=-e0-e1
    assert np.all(et>0) and np.all(a+t*e1>0)
    j=np.arange(2*terms+1)
    coef=np.ones_like(j,dtype=float)
    coef[0]=.5
    pmf=np.array([comb(terms,l)*2.**(-terms) for l in range(terms+1)])
    coef[terms:]=np.cumsum(pmf[::-1])[::-1]
    coef[1::2]*=-1
    q=np.r_[1.,c+1j*np.pi*j][None,:]
    f1=1+q*(np.exp(S+lt)*(1-a*t*t))[:,None]
    f2=1+q*a*np.exp(3*v)[:,None]
    y=q*np.exp(4*v-S/3)[:,None]
    # np.log1p(complex) can round away the real part at tiny arguments.
    def log_one(L):
        small=abs(L)<1e-6
        out=np.empty_like(L)
        u=L[small]
        out[small]=u*(1+u*(-.5+u/3))
        out[~small]=np.log1p(L[~small])
        return out
    lr=log_one(y*e0[:,None]/f1)+log_one(y*e1[:,None]/f2)+log_one(y*et[:,None])
    # Stable factorization in the very small-shift regime.
    diff=2*np.exp(-alpha*lr/2)*np.sinh(alpha*lr/2)
    integrals=p*wt@(np.exp((Q*S+p*lt)[:,None]-alpha*(np.log(f1)+np.log(f2)))*diff)
    flux=integrals[0].real
    threshold=np.exp(c)*(coef@(integrals[1:]/q[0,1:]).real)
    return flux,threshold

def profile(S):
    return np.array([F[0].real+(F[1]*np.exp(-1j*beta*S)).real,M[0]+M[1]*np.cos(beta*S)])

def main():
    print('b, rho, C, xi, perturbation ratio bound',b,rho,C,xi,bound)
    print('scaled F,M minima',F[0].real-abs(F[1]),M[0]-M[1])
    S0=period*21
    phases=[0,np.pi,np.pi+np.angle(F[1]),np.pi+np.angle(F[1])+2*np.pi,3*np.pi]
    for j in (0,1):
        for t0 in (np.arccos(-1/b),2*np.pi-np.arccos(-1/b)):
            phases.append(t0+2*j*np.pi)
    rows=[]
    for theta in sorted(phases):
        S=S0+theta/beta
        coarse=np.array(transfer(S,10,-8,21,10,25))
        fine=np.array(transfer(S))
        theory=profile(S)
        print(S,'approx',fine,'max change',max(abs(fine-coarse)),'max residual',max(abs(fine-theory)))
        rows.append([S,*theory,*coarse,*fine])
        assert max(abs(fine-theory))<1e-7 and max(abs(coarse-fine))<1e-6
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow('L predicted_F predicted_M coarse_F coarse_M fine_F fine_M'.split())
        wr.writerows(rows)
if __name__=='__main__':
    main()
