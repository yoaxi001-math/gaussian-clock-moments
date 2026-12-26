"""Independent finite-profile checks. Usage: python -B reproduce/check_band.py

The Jacobi perturbation and Fourier support are exact rationals. Root counts
and complex integrals are floating-point diagnostics, not interval proofs.
"""
import csv
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, isfinite, pi
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import gamma, loggamma

HERE = Path(__file__).resolve().parent


def multiply(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def mean_power(i):
    """Mean of cos(theta)^i."""
    return F(comb(i, i // 2), 2**i) if i % 2 == 0 else F(0)


def construct(r, n, delta):
    w = [F(1)]
    for j in range(1, n - r + 1):
        w = multiply(w, [1 - delta * j, F(-1)])
    moments = [sum(a * mean_power(i + j) for i, a in enumerate(w))
               for j in range(2 * r + 1)]
    gram = [moments[i:i+r] + [-moments[i+r]] for i in range(r)]
    for i in range(r):
        # Exact unpivoted elimination. Positive pivots check positive
        # definiteness of this finite Gram matrix even for signed weights.
        pivot = gram[i][i]
        if pivot <= 0:
            raise ArithmeticError("Gram matrix lost positivity")
        gram[i] = [v / pivot for v in gram[i]]
        for h in range(r):
            if h != i:
                gram[h] = [v - gram[h][i] * u for v, u in zip(gram[h], gram[i])]
    q = [row[-1] for row in gram] + [F(1)]
    poly = multiply(w, q)
    # cos(theta)^i = sum_{j=0}^i 2^-i C(i,j) exp(i*(i-2j)*theta).
    coef = [sum(poly[i] * F(comb(i, (i-j)//2), 2**i)
                for i in range(j, n+1, 2)) * (2 if j else 1)
            for j in range(n+1)]
    assert not any(coef[:r]) and coef[r] and coef[n]
    return coef


def count_roots(coef):
    """Adaptive Taylor tests for zero-free or monotone arcs on the circle.

    A fixed mesh can miss pairs of roots. If any test remains inconclusive
    after 38 splits, reject the example instead of silently dropping an arc.
    """
    coef = np.asarray(coef, dtype=complex)
    coef = coef / np.abs(coef).sum()
    freq = np.arange(len(coef))
    # Bound local curvature from the Taylor expansion of f'' at the
    # midpoint. A global curvature bound subdivides excessively near the
    # small oscillations that split off a high-multiplicity zero.
    coeff_d2 = np.zeros((9, len(coef)), dtype=complex)
    coeff_d2[0] = -freq**2
    for j in range(1, len(coeff_d2)):
        coeff_d2[j] = coeff_d2[j-1]*(-1j*freq)/j
    tail = np.abs(coeff_d2[-1]) @ np.abs(coef)
    margin = 5e-14
    slopes, tests = [], 0

    def value(t):
        return float(np.real(coef @ np.exp(-1j * freq * t)))

    stack = [(0.137, 0.137 + 2*pi, 0)]
    while stack:
        a, b, depth = stack.pop()
        m, h = (a+b)/2, (b-a)/2
        z = coef * np.exp(-1j * freq * m)
        f, df = float(z.real.sum()), float(freq @ z.imag)
        curvature = tail
        for term in reversed(np.abs((coeff_d2[:-1] @ z).real)):
            curvature = curvature*h + term
        curvature += 1e-10
        tests += 1
        if abs(f) > abs(df)*h + curvature*h*h/2 + margin:
            continue
        if abs(df) > curvature*h + margin:
            fa, fb = value(a), value(b)
            if min(abs(fa), abs(fb)) > margin:
                if fa*fb < 0:
                    slopes.append(abs(df) - curvature*h)
                continue
        if depth >= 38:
            raise ArithmeticError("Taylor tests inconclusive")
        stack.extend([(a, m, depth+1), (m, b, depth+1)])
    return len(slopes), min(slopes, default=1.0), tests


def response(alpha, m, eps, beta, degree):
    """For R_G(h)=exp(-h^2/2), upper bound |density perturbation| / f."""
    p = 2*alpha*(m+1)/(m-1) - m
    omega = 4*alpha - p - m
    assert p > 0 and 0 < eps < min(5-m, m-3, omega*(m-3)/m)
    a = 1/12
    z = m + eps + 3j*beta*np.arange(degree+1)
    k = (p+z-alpha)/3
    A = 2/(z*(z+1))
    b = 2*(z-3)*A/(z+3)
    nu, w = (m-1)/2, (z-1)/2
    D = p/3 * a**(-k) * gamma(k)*gamma(alpha-k)/gamma(alpha) * (b*k-A*(alpha-k))
    factor = gamma(alpha+k)/D * 2**w / gamma(-w)
    d1, d2 = 1/(w-1)-2.5/w, 1.5/w-1/(w-1)
    assert max(abs(1/w + d1 + d2)) < 1e-13
    assert max(abs(1/(w-1) + 1.5*d1 + 2.5*d2)) < 1e-13
    relative = (1 + 2**(1+nu)*abs(d1) + 3**(1+nu)*abs(d2))
    relative *= gamma(nu)*np.exp(nu-1)/(nu-1)**nu
    A0 = alpha + k[0].real
    multiplier = np.exp(loggamma(alpha+k) - loggamma(A0))
    return multiplier, abs(factor)*relative


def profiles(k, r, n, J, multiplier, bound):
    for power in range(5, 14):
        delta = F(1, 2**power)
        try:
            q = construct(r, n, delta)
        except ArithmeticError:
            continue
        q += [F(0)] * (J-n)
        missing = [j for j in range(k, J+1) if q[j] == 0]
        for shift in ([13, 19, 25, 31, 37, 43] if missing else [0]):
            candidate = q[:]
            for j in missing:
                candidate[j] = F((-1)**j, 2**shift)
            assert all(candidate[k:]) and not any(candidate[:k])
            vec = np.asarray(candidate, dtype=float)
            try:
                mf, sf, nf = count_roots(vec*multiplier[:J+1])
                mm, sm, nm = count_roots(vec)
            except ArithmeticError:
                continue
            if (mf, mm) == (2*r, 2*n):
                rho = 0.25 / (np.abs(vec) @ bound[:J+1])
                assert isfinite(rho) and rho > 0
                return dict(k=k, r=r, n=n, J=J, N_F=mf, N_M=mm,
                            delta=str(delta) if n > r else "0", boost_pow=shift,
                            rho_quarter=f"{rho:.10g}", slope_test=f"{min(sf,sm):.6g}",
                            arcs_tested=nf+nm, coeff_cos=" ".join(map(str, candidate)))
    raise ArithmeticError(f"No resolved example for {(k,r,n,J)}")


def check_sector(alpha, m, eps, beta):
    """Numerically integrate the model G_l on the boundary and interior rays."""
    p = 2*alpha*(m+1)/(m-1) - m
    a = 1/12
    for ell in [m, m+eps, m+eps+3j*beta, m+eps-3j*beta]:
        k = (p+ell-alpha)/3
        delta = alpha - 1 + k
        A = 2/(ell*(ell+1))
        b = 2*(ell-3)*A/(ell+3)
        bracket = A*(ell-m)*(ell-1 + 4*alpha/(m-1))/(ell+3)
        K = p/3*a**(-k)*gamma(k)*gamma(alpha-k)/gamma(alpha)*bracket
        for phi in [-pi/2, -pi/6, 0, pi/6, pi/2]:
            s = np.exp(1j*phi)
            for derivative in [0, 1]:
                def outer(v):
                    # x=log(a t^3); use reciprocal variables on the two half-lines.
                    if v >= 0:
                        u = np.exp(-v)
                        inv = u/(s+u)
                        prod = np.exp((k-alpha)*v)/(s+u)**alpha
                    else:
                        u = np.exp(v)
                        inv = 1/(1+s*u)
                        prod = np.exp(k*v)*inv**alpha
                    h = b - (A+b)*inv
                    if derivative:
                        h = (1-2*alpha+alpha*inv)*h + (A+b)*inv*(1-inv)
                    return prod*h
                I = quad(outer, -np.inf, np.inf, epsabs=2e-14, epsrel=3e-13,
                         complex_func=True, limit=300)[0]
                calc = p*alpha/3*a**(-k)*s**(1-alpha)*I
                target = K*s**(-delta)*(-delta)**derivative
                err = abs(calc-target)/(1+abs(target))
                assert err < 5e-10
                yield dict(d=round(2*alpha), m=m, eps=eps, beta=beta, ell=str(ell),
                           arg_s=f"{phi:.9g}", derivative=derivative,
                           normalized_error=f"{err:.8g}")


def write_table(name, rows):
    with (HERE / name).open("w", newline="", encoding="utf-8") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)


def main():
    sector = []
    for args in [(1, 3.25, .01, .25), (3, 4, .08, 2/3), (4, 4.75, .1, 1.2)]:
        sector.extend(check_sector(*args))
    write_table("sector.csv", sector)
    print("rays:", len(sector), "max normalized absolute error:",
          max(float(row["normalized_error"]) for row in sector))
    degree = 5
    rows = []
    for beta in [2/3, 1.5]:
        multiplier, bound = response(3, 4, .08, beta, degree)
        for k, r, n, J in combinations_with_replacement(range(degree+1), 4):
            row = profiles(k, r, n, J, multiplier, bound)
            rows.append(dict(beta=beta, **row))
    write_table("bands.csv", rows)
    print("profiles:", len(rows), "smallest derivative test at simple roots:",
          min(float(row["slope_test"]) for row in rows))


if __name__ == "__main__":
    main()
