Supplement to the paper "The star Steiner ratio of the plane is 4/pi".

What is here
  prove.py                  proves all numerical statements of Section 10 (Table 4) with outward rounding
  part2.py                  the part of prove.py for Sections 5 to 8 (all constants, Table 3)
  iv.py                     interval arithmetic for prove.py; contains its own exp, cosh, sin, cos and pi
  second_check.py           second, separately written program for the same statements
  integer_check.py          third program: (12) and (15) once more, with integers only and without derivatives or convexity
  pair_certificate.txt      line 1: g, factor 0.1 of (15), factor 0.02 of (13); then gamma_j; lambda'_j; lambda''_j (Table 5)
  poisson_certificate.txt   four majorants of Section 8.1, three lines each:
                            "D A_0", then the numbers 1-r_j, then the weights w_j.  D bounds 2 h_* v for v = u_*, tau_2, tau_1, 2u_*
  Vk_upper.npy, Vk_second.npy   written by the first two programs (bounds V_1..V_60) and read by their last parts;
                            they need not be present before the run
  direct_test.py            plain numerical tests of the two main inequalities on explicit point sets; NOT part of the proof
  how_large_eps.py          how large the allowance eps_0 may be, and minima of the curves in Figure 2 (left); NOT part of the proof
  logs/                     outputs of the five programs
  SHA256.txt                check sums

How to run (Python 3 with numpy; second_check.py also needs mpmath), inside this folder
  python -I -B prove.py
  python -I -B second_check.py
  python -I -B integer_check.py       (only the standard library of Python; a few seconds)
  python -I -B direct_test.py
  python -I -B how_large_eps.py       (after prove.py)
The first two take about one minute each and less than 1 GB of memory. They stop with an error (AssertionError) at the first
comparison that fails and end with ALL REQUESTED PARTS PROVED and SECOND CHECK PASSED; integer_check.py ends
with INTEGER CHECK PASSED. Do not use the option -O, which switches the comparisons off.

What is assumed
  prove.py: correct rounding to nearest of + - * / and square root in double precision.  Each single operation is widened by one unit in
    the last place.  Long sums are exact and rounded once (math.fsum), or ordinary sums widened by 2n*2^-53 times the sum of the absolute
    values.  The powers r^k of the majorants come from repeated multiplication (cumprod), enlarged by the relative amount 1e-10 (error
    below 3e-11).  A few tails with a large reserve, such as 1e-11*(k_+^2+100)^(3/2), are evaluated in plain double precision.
  second_check.py: for the transforms, in addition, the usual accuracy of exp and sqrt of the library (covered by the allowance).
  integer_check.py: correct integer arithmetic only.

The search for the certificate (linear programming) is not included; the proof does not depend on it.

What depends on what
  Theorem 2 uses (11) and (12) only: part A1 of prove.py, a and c of second_check.py.
  Theorem 1 uses (13), (14), (15), the majorants, (24) and Table 3.
  Theorem 3 needs no program. Corollary 4 needs Theorem 1 and Theorem 1 of Fekete and Meijer.

Names in the logs
  "all five conditions": Table 3 and (24).
  rho = r_0, errd = r_N, om = omega, es = u_*, mu = bar mu, q2 = bound of |q_2|, epsmax = bound of eps_Y, em = eps_m,
  kap = kappa, Y = Upsilon, J = Psi, lam = Lambda, cB = c_U, gain = c-E(s_*), er, ost, oeta, ob = the losses (v) to (viii),
  go and outer = the two sides of (24). In direct_test.log: G* = G, B = U.
