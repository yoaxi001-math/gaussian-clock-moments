"""Numerical diagnostics for the simple-zero result. Run python -B reproduce/verify.py.
Uses the tabulated local determinants from math_oscillation.py.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import sys
from pathlib import Path
import csv
import numpy as np
from scipy.optimize import brentq
from scipy.special import beta, gamma, gammainc, roots_legendre, hyp1f1
root=Path(__file__).resolve().parent
old=root
sys.path.insert(0,str(old))
import math_oscillation as ref

alpha,p,a,z,K,delta=ref.alpha,ref.p,ref.a2,ref.z,ref.K,ref.delta
b,eps=delta.imag,z.real-4
HF=K
HM=K/gamma(1+delta)
def coef(n):
    _,B,C,_=ref.mats(n)
    def coeff(l,matrix):
        k=(p+l-alpha)/3
        A=matrix[0,0]
        tail=matrix[2:,2:].trace()
        return p/3*a**(-k)*gamma(k)*gamma(alpha-k)/gamma(alpha)*(tail*k-A*(alpha-k))
    return coeff(4,B),coeff(z,C)

def save(path,columns,rows):
    with (root/path).open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow(columns.split())
        wr.writerows(rows)

# Direct CDF-kernel check at shape 3 for the real-space first variation.
# This is *not* the exact threshold CDF of the two infinite-dimensional fields.
# Compute shift integrals from the lag, with complex z only in the input covariance.
def make_threshold(nv=12,nh=120):
    assert p==6 and alpha==3
    g,w=roots_legendre(nv)
    v=(np.arange(-8,19)[:,None]+(1+g)/2).reshape(-1)
    wt=np.tile(w/2,27)
    q=a*np.exp(3*v)
    def h(j):
        k=alpha+j
        val=np.empty_like(q)
        small=q<.25
        u=q[small]
        val[small]=(gammainc(k,1/u)-2*u*k*gammainc(k+1,1/u)
                    +u**2*k*(k+1)*gammainc(k+2,1/u))/gamma(alpha)
        u=q[~small]
        val[~small]=u**(-k)*hyp1f1(k,k+alpha,-1/u)/gamma(k+alpha)
        return val
    h0,h1=h(0),h(1)
    # Integrate two projections against the relative lag h=r^3.
    x,xw=roots_legendre(nh)
    r=(1+x)/2
    h=r**3
    factor=3*r*r*xw
    f0=factor*(1-h)
    f1=factor*(1-3*h+2*h**3)
    c=h**3/3
    osc=ref.cz*h**(z-1)
    def threshold(S):
        # In the actual relative lag expansion, (R_M-R_G)/t^3 =
        # h^3/3 + Re(C_z h^(z-1) t^(z-4)) + O(t).
        lag=c+(np.exp((z-4)*(v-S/3))[:,None]*osc).real
        d0=lag@f0
        d1=lag@f1
        return p*alpha*np.exp(eps*S/3)*np.dot(wt,np.exp(7*v)*(-(d0+d1)*h0+d1*h1))
    return threshold

def main():
    print('K, delta, H_M',HF,delta,HM)
    print('phase offset, ratio',-np.angle(gamma(1+delta))/b,np.exp(np.pi/b))
    bias_rows=[]
    prev=np.genfromtxt(old/'math_oscillation.csv',delimiter=',',names=True)
    for n in (24,32,48,64,96,128):
        c0,c1=coef(n)
        print('nodes, spurious K_m, |K_z err|, log_s where bias reaches amplitude',
              n,c0,abs(c1-K),3/eps*np.log(abs(c1/c0)))
        if n in (48,96):
            for row in prev:
                S,v=row['log_s'],row['scaled_Fdiff_'+str(n)]
                err=v-row['leading_cosine']
                bias=c0*np.exp(eps*S/3)
                kres=(c1*np.exp(-1j*b*S)).real
                bias_rows.append([n,S,err,bias,err-bias,v-bias-kres])
    save('bias.csv','n L old_error spurious_Km_scaled after_Km after_both',bias_rows)
    rows=[]
    m1,m2=make_threshold(9,48),make_threshold(16,88)
    for j in range(38,43):
        for kind,H in [('F',HF),('M',HM)]:
            t0=(np.angle(H)+np.pi*(j+.5))/b
            slope=(-1)**(j+1)*abs(H)*b
            if kind=='F':
                shift,Kn=coef(32)
                # Actual finite-window local determinant of the previous code, no cosine inserted.
                def f(S):
                    return ref.quadrature(32,12,S)
                def f2(S):
                    return f(S)-shift*np.exp(eps*S/3)
                raw=brentq(f,t0-.3,t0+.3,xtol=3e-10)
                adjusted=brentq(f2,t0-.3,t0+.3,xtol=3e-10)
                expected=(np.angle(Kn)+np.pi*(j+.5))/b
            else:
                f2=m2
                raw=brentq(m1,t0-.3,t0+.3,xtol=3e-10)
                adjusted=brentq(m2,t0-.3,t0+.3,xtol=3e-10)
                expected=t0
            ds=1e-3
            obs_slope=(f2(adjusted+ds)-f2(adjusted-ds))/(2*ds)
            rows.append([kind,j,t0,raw,adjusted,adjusted-t0,adjusted-expected,slope,obs_slope])
            print(*rows[-1],flush=True)
            assert abs(adjusted-expected)<1e-6 and abs(obs_slope/slope-1)<1e-4
    save('roots.csv','clock j Lpred Lraw Lchecked diff_to_limit diff_to_grid slope_pred slope_checked',rows)

if __name__=='__main__':
    main()
