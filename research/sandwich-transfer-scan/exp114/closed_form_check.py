# l(z^n - 1) = int_0^{2pi} |2cos(t/2)|^{-(n-1)/n} dt = 2*pi*Gamma(1/n)/Gamma((n+1)/(2n))^2
# (sum over the n roots of p(z)=e^{it} of 1/|p'(z)|, Beta integral). Used only to validate the quadrature.
from math import gamma, pi
import sys
sys.path.insert(0, '.')
from flint import arb
import lem4
for n in [2, 3, 8, 16, 32]:
    lem4.setprec(n)
    c, dc = lem4.poly_from_crit([0j]*(n-1), arb(-1))
    q = lem4.length(c, dc, panels=24)
    cf = 2*pi*gamma(1/n)/gamma((n+1)/(2*n))**2
    print(n, q, cf, abs(q-cf))
