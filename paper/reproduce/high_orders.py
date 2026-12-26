"""Independent check for critical orders 9*alpha and 16*alpha, and adjacent regimes.
R=cos(t)^4 has rank five. All calculations use natural logarithms and T=1.
"""
import csv
from math import comb,log,prod
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre,beta,logsumexp

def det_grid(S,n):
    # Partition log t into intervals of width 2. Below -S-40 use the t^p bound.
    u,w=roots_legendre(n)
    lt=(np.arange(-S-40,0,2)[:,None]+1+u).ravel()
    weights=np.tile(w,len(lt)//n)
    x,q=roots_legendre(16)
    x=x/2
    h=np.exp(lt)[:,None]*x
    # cos(t(u-v))^4 is a sum of 5 separable features. Divide each by t^j.
    fs=np.stack([np.sqrt(comb(4,j))*np.cos(h)**(4-j)*
                 (x*np.sinc(h/np.pi))**j*np.sqrt(q/2) for j in range(5)],axis=-1)
    gram=fs.transpose(0,2,1)@fs
    logsc=S+lt[:,None]*np.arange(1,10,2)
    logplus=np.logaddexp(0.,logsc)
    reg=np.exp(.5*(logsc-logplus))
    mat=gram*reg[:,None,:]*reg[:,:,None]+np.exp(-logplus)[:,:,None]*np.eye(5)
    signs,lds=np.linalg.slogdet(mat)
    assert np.all(signs>0)
    return lt,np.log(weights),logplus.sum(axis=1)+lds

def c(k):
    # Squared norms of monic shifted Legendre polynomials, times leading features.
    return prod(comb(4,j)/((2*j+1)*comb(2*j,j)**2) for j in range(k))

def sweep(n):
    rows=[]
    for S in [400,800]:
        lt,lw,ld=det_grid(S,n)
        for d in [1,2,3]:
            alpha=d/2
            for r in [6,9,12,16,20]:
                p=alpha*r
                k=int(np.sqrt(r))
                a=(p-alpha*k*k)/(2*k+1)
                z=alpha*k+a
                v=np.exp(log(p)+logsumexp(lw+p*lt-alpha*ld+S*z))
                B=(p*c(k)**(-alpha)*(1/(2*k-1)-1/(2*k+1)) if a==0 else
                   p/(2*k+1)*c(k)**(a-alpha)*c(k+1)**(-a)*beta(a,alpha-a))
                rows.append([S,d,r,p,z,int(a==0),v,B])
    return np.array(rows)

if __name__=='__main__':
    high=sweep(48)
    low=sweep(32)
    grid=np.max(abs(high[:,6]/low[:,6]-1))
    print('quadrature relative change',grid)
    x,y=np.split(high,2)
    measured=np.where(y[:,5]==1,(y[:,6]-x[:,6])/400,y[:,6])
    relative=measured/y[:,7]-1
    print('max relative difference',np.max(abs(relative)))
    print('d=2 normalized critical moments (raw / S, predicted, difference estimate)')
    for v,b in zip(y,measured):
        if v[1]==2 and v[5]: print(v[3],v[6]/800,v[7],b)
    assert grid<2.e-4 and np.max(abs(relative))<.005
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow('d p_over_alpha p zeta critical scaled_400 scaled_800 predicted_coeff estimate rel_error'.split())
        w.writerows(np.c_[y[:,1:6],x[:,6],y[:,6:],measured,relative])
