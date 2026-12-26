"""Exact Lorentzian void determinant, d=2, T=1. No matrix discretization."""
import csv
from pathlib import Path
from math import exp,sqrt,pi,expm1
from scipy.integrate import quad

def check(s):
    g=sqrt(1+2*s)
    # u=g*t. The exponentially tiny tail beyond u=90 is dropped.
    def integrand(u):
        bracket=1+exp(-2*u)-(1+s)/g*expm1(-2*u)
        return 4*u*exp(u/g-u)/bracket
    v=quad(integrand,0,min(90,g),points=[1/g,.01,.1,1,5,20],epsabs=1e-24,epsrel=2.e-11)[0]
    return s**1.5*v/g**2
if __name__=='__main__':
    c=pi*pi/(2*sqrt(2))
    rows=[[s,check(s),c] for s in (1.e4,1.e8,1.e12,1.e16)]
    assert abs(rows[-1][1]/c-1)<2.e-6
    print(rows)
    with Path(__file__).with_suffix('.csv').open('w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['s','scaled_F2','asymptotic'])
        w.writerows(rows)
