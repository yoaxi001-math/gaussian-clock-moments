"""Independent Galerkin evaluation of the constant after the log-log term.
n=1, C=2, alpha=1. Matrix elements use Sadov (2003), Theorem 2.
No approximations to R at nonzero lag are used. Run with Python, NumPy and SciPy.
"""
import csv
from math import log
from pathlib import Path
import numpy as np
from scipy.integrate import quad

def legendre_kernel(order):
    # P_i=orthonormal shifted Legendre. X represents multiplication by x-1/2.
    # Include two extra degrees to make the compressed product exact.
    v=np.arange(order+4,dtype=float)
    i=v[:,None]
    j=v[None,:]
    a=(i+j)*(i+j+2)*((i-j)**2-1)
    log_kernel=np.divide(2*np.sqrt((2*i+1)*(2*j+1)),a,
                         out=np.zeros_like(a),where=((i+j)%2==0)&(i+j>0))
    log_kernel[0,0]=-1.5
    k=v[1:]
    off=k/(2*np.sqrt((2*k-1)*(2*k+1)))
    X=np.diag(off,1)+np.diag(off,-1)
    # H=[2(x-y)^2 log|x-y|]; B is the restriction to degrees >=2.
    XL=X@log_kernel
    H=2*(X@XL+(X@XL).T-2*XL@X)
    return H[:-2,:-2]

def compression(order):
    H=legendre_kernel(order)
    total=-H[0,0]-H[1,1] # Tr H=0
    vals=np.linalg.eigvalsh(H[2:,2:])
    assert np.all(vals>0)
    return vals,total-vals.sum(),total

def constant(order):
    vals,tail,total=compression(order)
    def logh(y):
        return -np.sum(np.log1p(y*vals))
    # Change y to 1/x for y > 1. Integrate on two unit intervals.
    def fun(x):
        return np.expm1(logh(x))/x+np.exp(logh(1/x))/x
    def norm(x):
        return np.exp(logh(x))+np.exp(logh(1/x))/x**2
    val,err=quad(fun,0,1,epsrel=3e-13,epsabs=3e-13)
    integ,err2=quad(norm,0,1,epsrel=3e-13,epsabs=3e-13)
    hi=val+log(1/9)
    lo=hi-tail*integ
    return order,total,tail,integ,lo,hi,err,err2

if __name__=='__main__':
    rows=[constant(r) for r in (8,16,32,64,128,256,512)]
    print('N, trace B, trace omitted, integral h_N, C low, C high, quadrature error estimates')
    for r in rows: print(*r)
    assert rows[-1][5]-rows[-1][4]<2e-5
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow('rank trace_B trace_omitted integral_h_N lower_C upper_C est_abs_error_C est_abs_error_h_N'.split())
        wr.writerows(rows)
