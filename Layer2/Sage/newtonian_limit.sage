#!/usr/bin/env sage
# newtonian_limit - Newton's mechanics as phi -> 1, and the first corrections in v^2/c^2
# Supplementary Materials (SR-EM): step [N1], Sec. S5 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), pp.53-55: classically
#   conservative dH = dT + dV = 0 "therefore for this system with only one work term
#   the force is a function of position only"; an E-conservative system that is also
#   classically conservative "must have no forces F which may depend upon velocity ...
#   and must be functions of positions only"; "if phi(q) = 1, then F must be a
#   function of only q and classical mechanics results"; for an isentropic system
#   dU = F dq is "the classical work-energy theorem if phi = 1"; with U = (1/2) m qdot^2
#   (Eq 42), m qddot = F, "or Newton's second law". The relativistic forms expanded
#   here are those of relativistic_mechanics (S2, Report Eqs 45-54).
#
# Claim checked (N1 of the SR-EM project): Newtonian mechanics is the phi -> 1 case of
# DT's mechanics, and the first corrections in v^2/c^2 are those of SR.
#   A. phi = 1 (Report p.54): exactness of dS = dU - F dq forces F = F(q); the
#      isentropic condition dS = 0 is the work-energy theorem m v dv = F dx and gives
#      Newton's second law m a = F; F = -dV/dx, so H = T + V is conserved; with
#      dE = 0 and dU = 0 the force vanishes (the Report's distinction between
#      E-conservative and classically conservative).
#   B. Leading order of S2: phi = 1 - v^2/2c^2 + ..., so the real force phi Fhat ->
#      Fhat(x); L -> T - V, p -> m v, H -> T + V, E -> mc^2 + T: the rest energy is a
#      constant and drops out of Newton's equations.
#   C. First corrections (order v^2/c^2): L = T - V + m v^4/8c^2, p = m v (1 + v^2/2c^2),
#      kinetic energy (1/2) m v^2 + 3 m v^4/8c^2, equation of motion
#      m a (1 + 3 v^2/2c^2) = Fhat; constant force x = F t^2/2m - F^3 t^4/8 m^3 c^2;
#      proper time dt (1 - v^2/2c^2); velocity addition u + v - uv(u + v)/c^2; the
#      boost reduces to the Galilean x' = x - vt, t' = t.
#   D. Correspondence in the Report's own terms: the corrections are carried entirely
#      by phi; the Newtonian forces are exactly the velocity-independent ones.
#   E. CONTROLS: friction F = -b v with phi = 1 makes dS inexact (velocity-dependent
#      forces lie outside the reversible, isentropic class); a wrong velocity factor
#      phi = 1 - v^2/c^2 gives the same Newtonian limit but the wrong first correction
#      (E^2 - (pc)^2 drifts at order v^2), so the leading order alone cannot
#      select phi and the first correction can.
#
# Inputs: CONTEXT P = 0, isentropic (dS = 0), v << c; premise U = (1/2) m v^2 with m the
#   rest mass (as in S2). No new premise.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


c, m, F0, b = var('c m F0 b', domain='positive')
x, v, t, u, a = var('x v t u a', domain='real')
assume(v < c, v > -c, u < c, u > -c)
phi = sqrt(1 - v ** 2 / c ** 2)
gam = 1 / phi
V = function('V')(x)
Fh = -diff(V, x)
U = m * v ** 2 / 2
N = 6   # Taylor order in v


def ser(e, n=N):
    return taylor(e, v, 0, n)


print("=" * 70)
print("newtonian_limit.sage")
print("=" * 70)

print("\n(A) phi = 1: Newtonian mechanics (Report pp.53-55)")
Fx = function('Fx')(x)
cond = lambda F: diff(diff(U, v), x) - diff(-F, v)       # dM/dx - dN/dv with M = dU/dv, N = -F
ok("phi = 1: exactness of dS = (dU/dv) dv - F dx holds for F = F(x) (Report p.54)", zero(cond(Fx)))
X = function('X')(t)
lhs = diff(U, v).subs(v=diff(X, t)) * diff(X, t, 2)     # dU/dt along the path
rhs = Fx.subs(x=X) * diff(X, t)                          # F dx/dt
ok("isentropic dS = 0: dU = F dx (work-energy theorem) = v (m a - F), so m a = F for v != 0 (Eq 42)",
   zero(lhs - rhs - diff(X, t) * (m * diff(X, t, 2) - Fx.subs(x=X))))
H = U + V
ok("F = -dV/dx: H = T + V has dH/dt = v (m a - F) = 0 on Newton's equation",
   zero(diff(H, v) * a + diff(H, x) * v - v * (m * a - Fh)))
dxs = var('dxs')
dE = 0 - Fx * dxs                                        # dE = dU - F dx with dU = 0
ok("dE = 0 and dU = 0 for every dx force F = 0 (E-conservative is not classically conservative)",
   bool(dE.coefficient(dxs) == -Fx) and not zero(dE))

print("\n(B) Leading order of the S2 relativistic forms")
L = m * c ** 2 * (1 - phi) - V
p = m * v * gam
Hr = m * c ** 2 * (gam - 1) + V
E = m * c ** 2 * gam
ok("phi = 1 - v^2/2c^2 + O(v^4): phi -> 1 as v/c -> 0", zero(ser(phi, 2) - (1 - v ** 2 / (2 * c ** 2))))
ok("real force phi Fhat -> Fhat(x) at leading order", zero(ser(phi * Fh, 1) - Fh))
ok("L -> T - V", zero(ser(L, 2) - (U - V)))
ok("p -> m v", zero(ser(p, 1) - m * v))
ok("H -> T + V", zero(ser(Hr, 2) - (U + V)))
ok("E = gamma m c^2 -> m c^2 + T: the rest energy is a constant and drops out of the motion",
   zero(ser(E, 2) - (m * c ** 2 + U)))

print("\n(C) First corrections, order v^2/c^2")
ok("L = T - V + m v^4/8c^2 + O(v^6)", zero(ser(L, 4) - (U - V + m * v ** 4 / (8 * c ** 2))))
ok("p = m v (1 + v^2/2c^2) + O(v^5)", zero(ser(p, 3) - m * v * (1 + v ** 2 / (2 * c ** 2))))
ok("kinetic energy mc^2(gamma - 1) = (1/2) m v^2 + 3 m v^4/8c^2 + O(v^6)",
   zero(ser(Hr - V, 4) - (U + 3 * m * v ** 4 / (8 * c ** 2))))
eom = diff(p, v) * a                                     # d p/dt = (dp/dv) a
ok("equation of motion d(gamma m v)/dt = m a (1 + 3 v^2/2c^2) + O(v^4) = Fhat",
   zero(taylor(eom, v, 0, 2) - m * a * (1 + 3 * v ** 2 / (2 * c ** 2))))
T_ = var('T_', domain='positive')
xc = (m * c ** 2 / F0) * (sqrt(1 + (F0 * T_ / (m * c)) ** 2) - 1)
ok("constant force: x = F t^2/2m - F^3 t^4/(8 m^3 c^2) + O(1/c^4)",
   zero(taylor(xc, T_, 0, 4) - (F0 * T_ ** 2 / (2 * m) - F0 ** 3 * T_ ** 4 / (8 * m ** 3 * c ** 2))))
ok("proper time dtau = dt (1 - v^2/2c^2) + O(v^4)", zero(ser(phi, 3) - (1 - v ** 2 / (2 * c ** 2))))
w = (u + v) / (1 + u * v / c ** 2)
eps = var('eps')
wser = taylor(w.subs(u=eps * u, v=eps * v), eps, 0, 3).subs(eps=1)
ok("velocity addition w = u + v - uv(u + v)/c^2 + O(1/c^4)", zero(wser - (u + v - u * v * (u + v) / c ** 2)))
cinv = var('cinv')                                       # 1/c
tp = (t - v * x * cinv ** 2) / sqrt(1 - v ** 2 * cinv ** 2)
xp = (x - v * t) / sqrt(1 - v ** 2 * cinv ** 2)
ok("boost -> Galilean x' = x - v t, t' = t at 1/c = 0", zero(tp.subs(cinv=0) - t) and zero(xp.subs(cinv=0) - (x - v * t)))

print("\n(D) Correspondence in the Report's terms")
cc = var('cc', domain='positive')
ok("c -> oo (phi -> 1): L -> T - V, p -> m v, H -> T + V exactly",
   zero(limit(L.subs(c=cc), cc=oo) - (U - V)) and zero(limit(p.subs(c=cc), cc=oo) - m * v)
   and zero(limit(Hr.subs(c=cc), cc=oo) - (U + V)))
ok("the real force phi Fhat differs from Newton's Fhat by - v^2 Fhat/2c^2 at first order",
   zero(ser(phi * Fh - Fh, 3) + v ** 2 * Fh / (2 * c ** 2)))

print("\n(E) CONTROLS")
ok("friction F = -b v with phi = 1: dM/dx - dN/dv = -b != 0, dS inexact (velocity-dependent forces are not reversible)",
   zero(cond(-b * v) + b) and not zero(cond(-b * v)))
phiW = 1 - v ** 2 / c ** 2                               # wrong velocity factor
pW = m * v / phiW
EW = m * c ** 2 / phiW
ok("wrong phi = 1 - v^2/c^2: same Newtonian limit (p -> m v)", zero(ser(pW, 1) - m * v))
ok("but E^2 - (pc)^2 = m^2c^4/(1 - v^2/c^2) drifts already at order v^2: the first correction selects phi",
   not zero(taylor(EW ** 2 - (pW * c) ** 2, v, 0, 4) - (m * c ** 2) ** 2)
   and zero(taylor(E ** 2 - (p * c) ** 2, v, 0, 6) - (m * c ** 2) ** 2))

print("\nAll checks passed.")
