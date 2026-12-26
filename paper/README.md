# Critical moments and order reversals for clocks driven by squared Gaussian fields

This directory is the full source of a revised anonymous research manuscript. Build from this directory with `tectonic critical_moments.tex`. Running XeLaTeX repeatedly until the references settle is another option. The prebuilt vector figures are included. No network connection is needed for the calculations. A first TeX build may need to retrieve standard packages.

## Organization

- `critical_moments.tex` contains the abstract, introduction, clocks, long-window argument and transfer lemma.
- `classification.tex` proves the smooth and fractional moment laws.
- `integer.tex` gives the two-term critical expansion, uniform extension in the order and power-weighted limit law.
- `comparison.tex` proves the sign criterion and the asymptotics after cancellation.
- `border.tex` proves the classification of both crossing counts in a specified harmonic band at the cancellation order. It includes the earlier existence examples as special cases.
- `edge.tex` proves the nonlinear tail offset at the first boundary, including a Matérn example.
- `examples.tex` and `references.tex` complete the manuscript.

## Reproduction

The numerical checks were run with CPython 3.14.7, NumPy 2.5.5 and SciPy 1.18.1. The vector graphics use ReportLab 4.4.9. The plotting step can run in a separate Python environment. Use one BLAS thread for the many small matrices if available. Run from the directory containing this file.

```text
python -B reproduce/high_orders.py
python -B reproduce/integer_check.py
python -B reproduce/integer_constant.py
python -B reproduce/offset.py
python -B reproduce/integer_threshold.py
python -B reproduce/crossing.py
python -B reproduce/crossing_check.py
python -B reproduce/optical.py
python -B reproduce/math_oscillation.py
python -B reproduce/verify.py
python -B reproduce/asymmetry.py
python -B reproduce/check_band.py
python -B reproduce/check_endpoint.py
python -B reproduce/figures.py
```

Each table is saved next to the corresponding script. The logarithms in the calculation are natural. The horizontal coordinate of the offset plot is the base-10 logarithm of the natural logarithm of flux.

| Output | Interpretation |
|---|---|
| `high_orders.csv` | Rank-five kernel. Secant estimate for critical orders and scaled coefficient for the other orders. |
| `integer_check.csv` | Full kernel at the logarithmic endpoint and neighboring orders. |
| `integer_constant.csv` | Projection of the residual kernel. The lower and upper values account for the trace deficit only. |
| `offset.csv` | Direct finite-flux offsets at 52, 84 and 124 spatial nodes. |
| `integer_threshold.csv` | Euler-accelerated transform inversion and real-axis quadrature on the same Legendre compression. The column `delta` equals `r log S`. Use the final two columns for the difference from the uniform formula. |
| `crossing.csv` and `curves.csv` | Numerical roots, contour remainder estimates, signed differences and plotting values. Plots and tables use Matérn minus Gaussian. The comparison theorem uses the opposite sign. |
| `crossing_check.csv` | Alternative quadrature after a quadratic change of window length, using exponential residues again. |
| `optical.csv` | Independent Lorentzian determinant integration at two quadratures. |
| `math_oscillation.csv` | Eight consecutive asymptotic extrema. The computation uses a local kernel truncation. The theorem uses the exact mixtures. |
| `bias.csv` and `roots.csv` | Leading-coefficient error from spatial discretization and a check on five successive log zeros. The threshold calculation checks the first-order convolution. |
| `asymmetry.csv` | Positive flux profile with alternating threshold sign. Numerical inversion uses a three-mode approximation only. |
| `bands.csv` and `sector.csv` | Rational construction with numerical root checks in 252 harmonic bands and count combinations, and checks of 120 complex-ray integral values and derivatives. |
| `endpoint.csv` | The residual determinant, truncated spectra and a Minkowski bound for the omitted eigenvalues at the exceptional Matérn scale. |

The programs use log-domain arithmetic and rescaled Gram matrices. Numerical checks are diagnostic. Truncation estimates do not certify floating-point or quadrature accuracy. The analytical results give lower bounds on the number of sign changes away from the exceptional order when the crossing criterion holds. At equality the leading covariance data permit multiple behaviors. The example with infinitely many reversals uses an intentionally oscillatory correction.

The manuscript has no assigned authors or affiliations. Author information, disclosures, funding and any venue-specific declarations must be verified by the authors before submission.
