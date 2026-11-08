#!/usr/bin/env sage
# relativistic_mechanics - momentum, Lagrangian, Hamiltonian and E^2 = p^2c^2 + m^2c^4
# Supplementary Materials (SR-EM): step [S2], Sec. S4 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), pp. 55-62: Eq (45)
#   (exactness of dS forces F = phi(qdot) F(q)), Eqs (46)-(48) (momentum
#   p = (1/phi) dU/dqdot, dS and dL, equations of motion), Eq (49) (phi taken from
#   mass-spectrometer data), Eq (50) (L = mc^2 [1 - sqrt(1 - qdot^2/c^2)] - V),
#   Eqs (51)-(53) (H = qdot p - L = mc^2 (gamma - 1) + V), Eq (54)
#   (E^2 = E0^2 + (pc)^2), p.61-62 (H "is not the energy of the system", which is
#   u = (1/2) m qdot^2; the mass in the first law is the rest mass). The Report takes
#   phi from experiment; its FORM is derived in the Book (Williams 2011, Eqs
#   5.110-5.120; checked in Layer1/Sage/velocity_factor_form.sage) and here enters
#   as the arc-length ratio of the metric (same_c_maxwell_mechanics, part B).
#
# Claim checked (S2 of the SR-EM project): with U = (1/2) m v^2 (m the rest mass),
# the first law dE = dU - F dx and the second-law integrating factor
# phi = sqrt(1 - v^2/c^2), DT's mechanics IS special-relativistic mechanics.
#   A. Eq 45: dS = (dU - F dx)/phi is exact iff F/phi depends on x only, so the
#      "real" force F = phi(v) Fhat(x) is velocity dependent and Fhat is the SR force.
#   B. Eq 46: p = (1/phi) dU/dv = m v / sqrt(1 - v^2/c^2); Eq 50: the Lagrangian
#      L = int p dv - V = mc^2 (1 - phi) - V, i.e. -mc times the metric's arc length
#      per unit time plus a constant; Euler-Lagrange gives dp/dt = Fhat = -V'.
#   C. Eqs 51-54: H = v p - L = mc^2 (gamma - 1) + V is conserved on the motion;
#      Hamilton's equations from H(x, p) = c sqrt(p^2 + m^2 c^2) - mc^2 + V return
#      the same motion; E = gamma m c^2 obeys E^2 = (pc)^2 + (mc^2)^2, which is the
#      norm of the four-momentum p_j = m dx_j/dtau of the x0 = ict metric. In 3D the
#      Lagrangian -mc^2/gamma + (q/c) A.v - q Phi gives E1's Lorentz force with p = gamma m v.
#   D. No massive particle reaches c: finite H - V gives finite gamma and v < c; the
#      work to reach v diverges as v -> c; a constant force drives v -> c, never past;
#      m = 0 gives v = c exactly.
#   E. The Report's own remark (p.61-62): the path-independent function
#      S = int p dv + V is NOT the conserved H; they agree to O(v^2) and
#      H - S = mc^2 (1 - phi)^2 / phi = m v^4/(4 c^2) + ... >= 0. Recorded, as the
#      Report records it; the recovery concerns the dynamics and H.
#   F. CONTROLS: phi = 1 gives Newton (no speed limit under a constant force); a
#      velocity-independent real force F = Fhat(x) with phi != 1 makes dS inexact;
#      phi built with c' != c puts the particle speed limit and the massless speed at
#      c', not at the light speed c of the field equations (E4).
#
# Inputs: CONTEXT P = 0 (route 3, mechanics without thermodynamics), near
#   equilibrium; U = U(v) = (1/2) m v^2 (the premise of velocity_factor_form);
#   IDENTIFICATION arc length measured by c (Report Eq 17, Layer 1).
# NOT here: kinematics (time dilation, contraction, velocity addition: S3); the
#   Newtonian limit as a separate statement (N1).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


c, m, q, F0 = var('c m q F0', domain='positive')
x, v, t, p = var('x v t p', domain='real')
assume(v < c, v > -c)
phi = sqrt(1 - v ** 2 / c ** 2)
gam = 1 / phi
V = function('V')(x)
Fh = -diff(V, x)                     # conservative force, position only (Report p.54)
U = m * v ** 2 / 2                   # rest mass m (Report p.62)

print("=" * 70)
print("relativistic_mechanics.sage")
print("=" * 70)

print("\n(A) Eq 45: exactness of dS = (dU - F dx)/phi forces F = phi(v) Fhat(x)")
# dS = M dv + N dx with M = (dU/dv)/phi, N = -F/phi; exact iff dM/dx = dN/dv
F_real = phi * Fh
M_ = diff(U, v) / phi
N_ = -F_real / phi
ok("F = phi(v) Fhat(x): d/dx[(dU/dv)/phi] = d/dv[-F/phi] (= 0), so dS is exact",
   zero(diff(M_, x) - diff(N_, v)))
ok("so the real force phi Fhat is velocity dependent while F/phi = Fhat(x) (Report p.62)",
   zero(F_real / phi - Fh) and not zero(diff(F_real, v)))

print("\n(B) Eqs 46-50: momentum and the Lagrangian")
pv = diff(U, v) / phi
ok("Eq 46: p = (1/phi) dU/dv = m v / sqrt(1 - v^2/c^2)", zero(pv - m * v * gam))
ell = m * c ** 2 * (1 - phi)
ok("Eq 50: ell = int_0^v p dv = mc^2 (1 - sqrt(1 - v^2/c^2)): d ell/dv = p and ell(0) = 0",
   zero(diff(ell, v) - pv) and zero(ell.subs(v=0)))
L = ell - V
ok("L = mc^2 - mc (ds/dt) - V: -mc times the arc length of the metric ds = c dt phi (Eq 17), plus a constant",
   zero(L - (m * c ** 2 - m * c * (c * phi) - V)))
ok("dL/dv = p, dL/dx = Fhat (Eqs 47-48)", zero(diff(L, v) - pv) and zero(diff(L, x) - Fh))
X = function('X')(t)
Xd = diff(X, t)
onpath = lambda e: e.subs(v=Xd).subs(x=X)
Lt = onpath(L)
pt = onpath(pv)
EL = diff(onpath(diff(L, v)), t) - onpath(diff(L, x))
ok("Euler-Lagrange: d/dt[m v gamma] = -V'(x) = Fhat (the SR equation of motion)",
   zero(EL - (diff(pt, t) + diff(V, x).subs(x=X))))
ok("dp/dt = m gamma^3 a: the longitudinal mass of SR",
   zero(diff(pt, t) - m * diff(X, t, 2) * (1 - Xd ** 2 / c ** 2) ** (-QQ(3) / 2)))

print("\n(C) Eqs 51-54: Hamiltonian, energy, four-momentum")
H = v * pv - L
ok("Eq 53: H = v p - L = mc^2 (gamma - 1) + V", zero(H - (m * c ** 2 * (gam - 1) + V)))
Ht = (Xd * pt - Lt)
ok("dH/dt = v (dp/dt - Fhat): H is conserved on the Euler-Lagrange motion",
   zero(diff(Ht, t) - Xd * EL))
Hp = c * sqrt(p ** 2 + m ** 2 * c ** 2) - m * c ** 2 + V
ok("H(x, p) = c sqrt(p^2 + m^2c^2) - mc^2 + V equals Eq 53 at p = m v gamma",
   zero(Hp.subs(p=pv) - H))
ok("Hamilton: dH/dp = v at p = m v gamma, -dH/dx = Fhat (same motion as Euler-Lagrange)",
   zero(diff(Hp, p).subs(p=pv) - v) and zero(-diff(Hp, x) - Fh))
E = m * c ** 2 * gam
ok("Eq 54: E = E0 + (H - V) = gamma mc^2 obeys E^2 = E0^2 + (pc)^2, E0 = mc^2",
   zero(E ** 2 - ((m * c ** 2) ** 2 + (pv * c) ** 2)) and zero(E - (m * c ** 2 + H - V)))
# four-momentum in x0 = ict, Euclidean sum; dtau = phi dt
p4 = [m * gam * I * c, m * gam * v, 0, 0]
ok("p_j = m dx_j/dtau in x0 = ict: p_j p_j = -m^2 c^2, with p_0 = i E/c",
   zero(sum(e ** 2 for e in p4) + m ** 2 * c ** 2) and zero(p4[0] - I * E / c))
# 3D with E1's coupling
Xs = [function('X%d' % a)(t) for a in (1, 2, 3)]
Vs = [diff(e, t) for e in Xs]
zs = var('z1 z2 z3', domain='real')
ws = var('w1 w2 w3', domain='real')
Phi = function('Phi')(*zs, t)
Aa = [function('A%d' % a)(*zs, t) for a in (1, 2, 3)]
on = {zs[a]: Xs[a] for a in range(3)}
onw = {ws[a]: Vs[a] for a in range(3)}
wsq = sum(e ** 2 for e in ws)
Lsym = -m * c ** 2 * sqrt(1 - wsq / c ** 2) + (q / c) * sum(Aa[a] * ws[a] for a in range(3)) - q * Phi
put = lambda e: e.subs(onw).subs(on)
vsq = sum(e ** 2 for e in Vs)
Ef = [(-diff(Phi, zs[a]) - diff(Aa[a], t) / c).subs(on) for a in range(3)]
Bf = [(diff(Aa[2], zs[1]) - diff(Aa[1], zs[2])).subs(on), (diff(Aa[0], zs[2]) - diff(Aa[2], zs[0])).subs(on),
      (diff(Aa[1], zs[0]) - diff(Aa[0], zs[1])).subs(on)]
vxB = [Vs[1] * Bf[2] - Vs[2] * Bf[1], Vs[2] * Bf[0] - Vs[0] * Bf[2], Vs[0] * Bf[1] - Vs[1] * Bf[0]]
good = True
for a in range(3):
    ELa = diff(put(diff(Lsym, ws[a])), t) - put(diff(Lsym, zs[a]))
    pa = m * Vs[a] / sqrt(1 - vsq / c ** 2)
    good = good and zero(ELa - (diff(pa, t) - q * (Ef[a] + vxB[a] / c)))
ok("3D: L = -mc^2/gamma + (q/c) A.v - q Phi gives d(gamma m v)/dt = q(E + v x B/c) (E1's force)", good)

print("\n(D) No massive particle reaches c")
K = var('K', domain='positive')       # kinetic part H - V = mc^2 (gamma - 1)
g_of_K = 1 + K / (m * c ** 2)
v2 = c ** 2 * (1 - 1 / g_of_K ** 2)
ok("finite H - V = K gives gamma = 1 + K/mc^2 and v^2 = c^2 (1 - 1/gamma^2) < c^2",
   zero(m * c ** 2 * (1 / sqrt(1 - v2 / c ** 2) - 1) - K) and bool((c ** 2 - v2).simplify_full() > 0))
ok("the work mc^2 (gamma - 1) to reach v diverges as v -> c", bool(limit(m * c ** 2 * (gam - 1), v=c, dir='-') == oo))
xt = (m * c ** 2 / F0) * (sqrt(1 + (F0 * t / (m * c)) ** 2) - 1)
vt = diff(xt, t)
ok("constant force F0: x(t) = (mc^2/F0)(sqrt(1 + (F0 t/mc)^2) - 1) solves dp/dt = F0, conserves H, v -> c",
   zero(diff(m * vt / sqrt(1 - vt ** 2 / c ** 2), t) - F0)
   and zero(m * c ** 2 * (1 / sqrt(1 - vt ** 2 / c ** 2) - 1) - F0 * xt)
   and bool(limit(vt, t=oo) == c) and bool((c ** 2 - vt ** 2).simplify_full() > 0))
pp = var('pp', domain='positive')
ok("m = 0: H = pc and v = dH/dp = c exactly (the massless particle moves at the metric's c)",
   zero(diff(c * sqrt(pp ** 2 + 0 * c ** 2), pp) - c))

print("\n(E) The Report's remark: the path-independent S is not the conserved H")
S_ = ell + V
ok("S = int p dv + V = mc^2 (1 - phi) + V (Report p.59, 'S = ell + V')", zero(S_ - (m * c ** 2 * (1 - phi) + V)))
ok("H - S = mc^2 (1 - phi)^2/phi >= 0: equal at v = 0, both = (1/2) m v^2 + V to O(v^2)",
   zero(H - S_ - m * c ** 2 * (1 - phi) ** 2 / phi)
   and zero(taylor(H - S_, v, 0, 3)) and zero(taylor(S_ - V, v, 0, 3) - m * v ** 2 / 2))
ok("leading difference m v^4/(4 c^2): S is not conserved on accelerated relativistic motion",
   zero(taylor(H - S_, v, 0, 4) - m * v ** 4 / (4 * c ** 2)))

print("\n(F) CONTROLS")
# phi = 1: Newtonian
pN = diff(U, v) / 1
ok("phi = 1: p = m v, H = (1/2) m v^2 + V; constant force gives v = F0 t/m, unbounded (no speed limit)",
   zero(pN - m * v) and zero(v * pN - (U - V) - (U + V)) and bool(limit(F0 * t / m, t=oo) == oo))
# velocity-independent real force with relativistic phi: inexact
N_bad = -Fh / phi
ok("real force F = Fhat(x) (no phi) with phi != 1: dS is NOT exact (Eq 45 fails)",
   not zero(diff(M_, x) - diff(N_bad, v)))
# phi with c' != c
cp = var('cp', domain='positive')
phip = sqrt(1 - v ** 2 / cp ** 2)
pvp = m * v / phip
Ep = m * cp ** 2 / phip
ok("phi built with c' : E^2 = (pc')^2 + (mc'^2)^2 and the massless speed is c', not the light speed c of E2/E4",
   zero(Ep ** 2 - ((pvp * cp) ** 2 + (m * cp ** 2) ** 2)) and not zero((Ep ** 2 - ((pvp * c) ** 2 + (m * c ** 2) ** 2))))

print("\nAll checks passed.")
