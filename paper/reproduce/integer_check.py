"""Direct discretization for the integer regularity example.
R(h)=1-h^2*log(1+1/h^2), d=2, T=1. Use log intensity L to avoid overflow.
"""
import csv
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre,beta
# No fitting or root solver is used.

def check(order,panels,depth,high):
    x,w=roots_legendre(order)
    x=x/2
    r=np.sqrt(w/2)
    basis=np.linalg.qr(np.stack((r,x*r),axis=1),mode='complete')[0]
    b=r[:,None]*basis
    h2=(x[:,None]-x[None,:])**2
    aux=h2*np.log(np.where(h2==0,1.,h2))
    reg=b.T@aux@b
    # Express the polynomial h^2 exactly in the constant/linear/complement basis.
    c0=b.sum(axis=0)
    c1=b.T@x
    c2=b.T@(x**2)
    c0[1:]=0.
    c1[2:]=0.
    c1[0]=0.
    poly=np.outer(c0,c2)+np.outer(c2,c0)-2*np.outer(c1,c1)
    eye=np.eye(order)
    def evaluate(L,y):
        # y=log(s*t^3), full log determinant minus log(1+s*t).
        logt=(y-L)/3
        logA=np.logaddexp(0,(2*L+y)/3)
        z=np.exp(y)
        small=np.exp(2*logt)
        B=reg+2*logt*poly
        if small>1e-17:
            B-=b.T@(h2*np.log1p(small*h2))@b
        B[0,:]*=np.exp(-logA/2)
        B[:,0]*=np.exp(-logA/2)
        sign,l=np.linalg.slogdet(eye+z*B)
        assert sign>0
        return l,logA
    # independent unscaled determinant at moderate intensities
    for s,t in [(1.,.2),(80.,.7),(1.e4,.05)]:
        lg,la=evaluate(np.log(s),np.log(s*t**3))
        v=t*t*h2
        R=1+v*np.log(np.where(v==0,1.,v)/(1+v))
        raw=np.linalg.slogdet(eye+s*t*np.outer(r,r)*R)[1]
        assert abs(raw-la-lg)<1.e-10
    u,ww=roots_legendre(panels)
    edges=np.linspace(-depth,high,int((high+depth)/2)+1)
    yy=(edges[:-1,None]+(u+1)[None,:]*np.diff(edges)[:,None]/2).ravel()
    wt=(np.diff(edges)[:,None]*ww/2).ravel()
    out=[]
    for L in [40.,80.,160.,320.,1.e3,1.e4,1.e5,1.e6,1.e7,1.e8]:
        # log st - log(1+st) is evaluated without subtracting large numbers.
        logkt=-np.logaddexp(0.,-(2*L+yy)/3)
        dets=np.array([evaluate(L,y)[0] for y in yy])
        def integrate(p):
            # s^((p+2)/3) F_p. No predicted log factors in quadrature.
            return p/3*wt@np.exp((p-1)*yy/3+logkt-dets)
        m2,m4,m5=map(integrate,[2,4,5])
        out.append([L,m2*L**(1/3),m4*L,m4*L/np.log(L),m5*L])
    return np.asarray(out)

if __name__=='__main__':
    coarse=check(28,8,88,10)
    fine=check(52,12,100,12)
    err=np.max(abs(fine[:,1:]/coarse[:,1:]-1),axis=0)
    slopes=np.diff(fine[:,2])/np.diff(np.log(fine[:,0]))
    b2=2/3*9**(1/3)*beta(1/3,2/3)
    print('max quadrature/grid changes',err)
    print('L, scaled F2, L*s^2 F4, last divided by log L, scaled F5',fine)
    print('B2',b2,'p4 secant',slopes[-1])
    assert np.all(err<.003)
    assert abs(fine[-1,1]/b2-1)<.002
    assert abs(slopes[-1]/12-1)<.002
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow('log_s B2_est s2F4_log_s s2F4_log_s_over_loglog_s B5_est p4_secant'.split())
        for i,row in enumerate(fine):
            wr.writerow([*row,slopes[i-1] if i else ''])
