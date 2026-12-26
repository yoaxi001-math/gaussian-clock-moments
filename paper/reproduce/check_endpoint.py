"""Independent boundary-scale constant checks. d=6, m=4, c=1/2, C=1/3."""
import csv
from math import cos, exp, factorial, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import gamma

HERE = Path(__file__).resolve().parent
PREF = 6 * 12**3
SCALE = PREF * gamma(-1.5) / 4


def stable_integrand(v):
    """v^-7 (1 - det(I+v^4 B)^(-3) - v^4/35); removable as v -> 0."""
    if v == 0:
        return 0.
    if v > 2:
        u = exp(-2*v)
        inv = (8*v**4*u/3) / (1 + 2*(cos(2*v)-2)*u + u*u)
        return (1-inv**3-v**4/35)/v**7
    # D=1+y, y=t/105+t^2 h. Avoid loss of all significant digits
    # from cancellation by first forming the quadratic numerator.
    t = v**4
    h = sum(24 * 16**j / factorial(4*j+4) * t**(j-2) for j in range(2, 16))
    ratio = 1/105+t*h
    y = t*ratio
    return v*(3*h-ratio**2*(6+8*y+3*y*y)/(1+y)**3)


def spectrum(count):
    # cos(x) - sech(x) = 0, avoiding growing hyperbolic functions.
    def characteristic(x):
        u = exp(-x)
        return cos(x) - 2*u/(1+u*u)
    roots = [brentq(characteristic, j*pi, (j+1)*pi, xtol=1e-14)
             for j in range(1, count+1)]
    return 4/np.array(roots)**4


def moment(weights):
    # E Z^(3/2) = 2/sqrt(pi) integral L''(u^2) du, L(t)=E exp(-t Z).
    def positive(u):
        x = u*u*weights
        L = np.exp(-3*np.log1p(x).sum())
        h = weights/(1+x)
        return L*(9*h.sum()**2 + 3*(h@h))
    return 2/sqrt(pi)*quad(positive, 0, np.inf, epsabs=1e-15, epsrel=2e-13)[0]


def main():
    opts = {"epsabs": 2e-16, "epsrel": 1e-13}
    K = PREF * (quad(stable_integrand, 0, 2, **opts)[0]
                + quad(stable_integrand, 2, np.inf, **opts)[0])
    assert K < -SCALE * (1/35)**1.5
    print(f"closed determinant K* = {K:.12f}, threshold = {K/gamma(5.5):.12f}")
    roots = spectrum(1024)
    print("first three eigenvalues", roots[:3])
    rows = []
    for n in [1, 4, 16, 64, 256, 1024]:
        tau = 1/105 - roots[:n].sum()
        val = moment(roots[:n])
        # Minkowski on the omitted modes, E(Gamma(3,1)^1.5)=Gamma(4.5)/2.
        upper = (val**(2/3) + tau*(gamma(4.5)/2)**(2/3))**1.5
        assert -SCALE*upper - 1e-10 <= K <= -SCALE*val + 1e-10
        rows.append(dict(modes=n, residual_trace=f"{tau:.10g}",
                         K_truncated=f"{-SCALE*val:.12f}",
                         K_with_tail_bound=f"{-SCALE*upper:.12f}",
                         K_determinant=f"{K:.12f}"))
    with (HERE / "endpoint.csv").open("w", newline="", encoding="utf8") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)
    print("last truncation", rows[-1])


if __name__ == "__main__":
    main()
