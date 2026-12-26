"""Check infinitely many reversals at d=6, m=4, p=6.
Use scaled covariance determinants, with the smooth kernel and the difference
separated before discretization. No leading sign or zero is imposed.
All logarithms are natural. This checks signs numerically, without interval bounds.
"""
from pathlib import Path
import csv
from math import pi
import numpy as np
from scipy.special import gamma, roots_legendre

alpha=3.
p=6.
a2=1./12
z=4.08+2j
w=(z-1.)/2
xi=.02
d1=1/(w-1.)-2.5/w
d2=1.5/w-1/(w-1.)
# f>=exp(-.5)*(.5**1.5)/Gamma(1.5)*u**(-2.5) on u>=1.
max_xi=np.exp(-.5)*.5**1.5/gamma(1.5)/(1.+2.**2.5*abs(d1)+3.**2.5*abs(d2))
assert xi<max_xi
cz=xi*2.**(-w)*gamma(-w)
# M - G has a cubic term, the complex power and a quartic term.
# The analytic tail correction follows by integrating g on [0,1], [1,2], [2,3].
c4=-.25+xi/8*(-1/(2-w)+7*d1/3+19*d2/3).real
k=(p+z-alpha)/3
az=2*cz/(z*(z+1))
btail=2*(z-3)/(z+3)*az
K=p/3*a2**(-k)*gamma(k)*gamma(alpha-k)/gamma(alpha)*(btail*k-az*(alpha-k))
delta=alpha-1+k

def mats(n):
    u,q=roots_legendre(n)
    h=abs(u[:,None]-u[None,:])/2
    # Orthogonal basis with the first two columns weighted constant and linear.
    v=np.sqrt(q/2.)
    U=np.linalg.qr(np.stack([v,v*u],axis=1),mode='complete')[0]
    U=v[:,None]*U
    def proj(A):
        B=U.T@A@U
        return (B+B.T)/2
    # Constant and linear diagonal of the reference are extracted exactly.
    Q=proj(-.5*h**2)
    Q[1:,1:]=0.
    B=proj(h**3/3.)
    C=proj(cz*h**3*np.exp((z-4)*np.log(np.where(h>0,h,1.))))
    Y=proj(h**4)
    return Q,B,C,Y

def quadrature(n,ng,S):
    Q,B,C,Y=mats(n)
    ga,gw=roots_legendre(ng)
    top=int(np.ceil(S/12)+5)
    nodes=(np.arange(-50,top)[:,None]+(ga+1)/2).ravel()
    wt=np.tile(gw/2,top+50)
    logt=nodes-S/3
    assert logt.max() < -37
    acc=0.
    for i in range(0,len(nodes),20):
        L=logt[i:i+20]
        t=np.exp(L)
        s1=S+L
        s3=S+3*L
        s4=S+4*L
        s5=S+5*L
        a=np.logaddexp(0,s1)
        b=np.logaddexp(0,np.log(a2)+s3)
        D=np.ones((len(L),n))
        D[:,0]=np.exp(-a/2)
        D[:,1]=np.exp(-b/2)
        D2=D[:,:,None]*D[:,None,:]
        def scale(r,M):
            return r[:,None,None]*M[None,:,:]
        # Smooth R_G retained through h^4. The difference is retained
        # through h^4 as well. On the sampled range t<exp(-37).
        R=np.eye(n)+D2*(scale(np.exp(s3),Q)+scale(np.exp(s5)/8,Y))
        E=D2*scale(np.exp(s4),np.ones_like(B))*(
            B+scale(np.exp((z-4)*L),C).real+scale(c4*t,Y))
        inv=np.linalg.inv(np.linalg.cholesky(R))
        W=inv@E@inv.transpose((0,2,1))
        lam=np.linalg.eigvalsh(W)
        assert lam.min()>-1
        log_ratio=np.log1p(lam).sum(axis=1)
        logG=a+b-np.log(np.diagonal(inv,axis1=1,axis2=2)).sum(axis=1)*2
        scaled=np.exp(delta.real*S+p*L-alpha*logG)*(-np.expm1(-alpha*log_ratio))
        acc+=p*float(wt[i:i+20]@scaled)
    return acc

if __name__=='__main__':
    print('max perturbation from sufficient positivity bound',max_xi)
    print('coefficient',K,'exponent',delta)
    rows=[]
    for j in range(38,46):
        S=(np.angle(K)+j*pi)/delta.imag
        pred=(K*np.exp(-1j*delta.imag*S)).real
        a=quadrature(48,12,S)
        b=quadrature(96,18,S)
        row=[S,pred,a,b,b-pred]
        print(*row,flush=True)
        rows.append(row)
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow('log_s leading_cosine scaled_Fdiff_48 scaled_Fdiff_96 discrepancy_96'.split())
        wr.writerows(rows)
    assert all(r[1]*r[2]>0 and r[1]*r[3]>0 for r in rows)
