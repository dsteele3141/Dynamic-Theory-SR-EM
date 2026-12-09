#!/usr/bin/env sage
# cp5_radiation_reaction - classic problem 5: the Abraham-Lorentz-Dirac problem
# Supplementary Materials (SR-EM): step [E8], Sec. S3 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), first law dU = phi dS + F.dx,
#   with dS = dtau >= 0; the Lorentz force from the first law's work term is derived in
#   Layer2/Sage/first_law_lorentz_force.sage (SR-EM E1).
# Context (standard, not derived here): Dirac (1938) obtains from momentum balance of
#   particle + retarded field the Abraham-Lorentz-Dirac (ALD) equation (c = 1, (+,-,-,-)):
#       m a = q F u + m tau0 (adot + (a.a) u),   tau0 = 2 q^2 / (3 m)   (Gaussian),
#   which is third order, has runaway solutions and (in Dirac's integral form)
#   pre-acceleration. Landau-Lifshitz (LL) replace adot by its value along the Lorentz
#   flow; Spohn (2000) shows LL is the first-order term of ALD's critical manifold.
#
# Inputs:
#   context        - SR-EM: Lorentz force q F u from the first law (E1); special relativity.
#                    ALD as the momentum balance (Dirac 1938).
#   identification - entropy = proper time (dS = dtau), as in problems 1-3.
#   premise        - the force in the first law is a function of the state (x, u): F.dx is
#                    a Pfaffian form on state space, so the equation of motion is second
#                    order (state = position + velocity; acceleration is not a state variable).
#   premise        - the second law dS >= 0 (one time orientation, problem 3).
#
# Results:
#   [R1] Larmor: the ALD self-force splits into a Schott term m tau0 adot (a total
#        derivative, reversible) and a Larmor term; the radiated power P = -m tau0 (a.a)
#        is an exact square (a is spacelike), so P >= 0, and the self-force keeps u.u = 1.
#   [R2] The paradoxes: with no external force ALD has runaways (energy -> infinity);
#        Dirac's non-runaway solution pre-accelerates before a pulse arrives.
#   [R3] Selection: under the state premise, m a = q F u + tau0 G(x, u) + O(tau0^2)
#        satisfies ALD to O(tau0^2) for EVERY trajectory iff G = G_LL (unique), and G_LL is
#        the textbook LL force; it keeps u.u = 1, vanishes with the field (no runaway),
#        and acts only where the field acts (no pre-acceleration). To all orders the
#        non-runaway (critical-manifold) solution is sum tau0^n f^(n)/m; LL = first two terms.
#   [R4] LL recovers Larmor exactly in synchrotron motion (uniform B).
#   [R5] Arrow: time reversal maps tau0 -> -tau0 (retarded -> advanced); the sign of tau0
#        is the T-odd input, and P >= 0 needs tau0 > 0: the problem-3 orientation.
#   [R6] Numbers (SI): tau0 = 6.27e-24 s; c tau0 / Compton = 2 alpha/3; the field where
#        LL and ALD differ is 3/(2 alpha) = 206 times the Schwinger field (quantum regime).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


print("=" * 70)
print("cp5_radiation_reaction.sage  (classic problem 5)")
print("=" * 70)

m, q, tau0 = var('m q tau0', domain='positive')
eta = diagonal_matrix(SR, [1, -1, -1, -1])     # 4D slice (+,-,-,-) of the DT metric


def dot(A, B):
    return (A.row() * eta * B.column())[0, 0]


# ---------------------------------------------------------------------------
print("\n[R1] Larmor term is an exact square; Schott term is a total derivative")
r, al, be, de = var('r al be de', domain='real')
u = vector(SR, [cosh(r), sinh(r), 0, 0])
a = vector(SR, [al * sinh(r), al * cosh(r), be, de])        # general a with u.a = 0
ok("u.u = 1 and u.a = 0 for the parametrisation",
   zero(dot(u, u) - 1) and zero(dot(u, a)))
ok("a.a = -(al^2 + be^2 + de^2): acceleration is spacelike, P = -m tau0 a.a >= 0",
   zero(dot(a, a) + al**2 + be**2 + de**2))

s = var('s', domain='real')
h = function('h')(s)                                         # rapidity along a line
U1 = vector(SR, [cosh(h), sinh(h), 0, 0])
A1 = U1.apply_map(lambda e: diff(e, s))
Ad1 = A1.apply_map(lambda e: diff(e, s))
Gam = m * tau0 * (Ad1 + dot(A1, A1) * U1)                   # ALD self-force
ok("u.adot = -(a.a), so the ALD self-force keeps u.u = 1 (u.Gamma = 0)",
   zero(dot(U1, Ad1) + dot(A1, A1)) and zero(dot(U1, Gam)))
P = -m * tau0 * dot(A1, A1)
ok("time component: Gamma^0 = d/ds(m tau0 a^0) - P u^0 (Schott + Larmor)",
   zero(Gam[0] - (diff(m * tau0 * A1[0], s) - P * U1[0])))
ok("1D ALD: Gamma = m tau0 h'' (sinh h, cosh h), so m h' = f + m tau0 h''",
   all(zero(Gam[i] - m * tau0 * diff(h, s, 2) * vector(SR, [sinh(h), cosh(h), 0, 0])[i])
       for i in range(4)))

# ---------------------------------------------------------------------------
print("\n[R2] Runaways and pre-acceleration of ALD (1D, rapidity w = h')")
A0 = var('A0', domain='positive')
w = A0 * exp(s / tau0)
ok("no external force: w = A0 exp(s/tau0) solves w = tau0 w' (runaway)",
   zero(w - tau0 * diff(w, s)))
hrun = A0 * tau0 * exp(s / tau0)
ok("runaway energy u^0 = cosh h -> infinity as s -> infinity",
   limit(cosh(hrun), s=oo) == oo)

f0, T = var('f0 T', domain='positive')
f = f0 * s**2 * (T - s)**2                                    # smooth pulse on [0, T]
C = integrate(exp(-s / tau0) * f, s, 0, T) / (m * tau0)
wpre = C * exp(s / tau0)                                      # Dirac's solution for s < 0
ok("Dirac non-runaway solution for s < 0 solves the force-free ALD", zero(wpre - tau0 * diff(wpre, s)))
Cn = C.subs(tau0=1, T=3, f0=1, m=1).n()
ok("pre-acceleration: w(s<0) = C exp(s/tau0) with C > 0 (C = %.4f at tau0=1,T=3)" % Cn, Cn > 0)
wLL_before = (0 + tau0 * 0) / m                               # f = f' = 0 for s < 0
ok("LL for s < 0: w = (f + tau0 f')/m = 0 (no pre-acceleration)", wLL_before == 0)
ok("pulse is C1 at its ends (f, f' vanish at 0 and T), so LL has no impulse",
   all(zero(e) for e in [f.subs(s=0), diff(f, s).subs(s=0), f.subs(s=T), diff(f, s).subs(s=T)]))

# ---------------------------------------------------------------------------
print("\n[R3] Selection of Landau-Lifshitz by the state premise (4D, general field)")
X = [var('x%d' % i, domain='real') for i in range(4)]
Uv = [var('u%d' % i, domain='real') for i in range(4)]
Fl = matrix(SR, 4, 4)
for i in range(4):
    for j in range(i + 1, 4):
        Fij = function('F%d%d' % (i, j))(*X)
        Fl[i, j] = Fij
        Fl[j, i] = -Fij
uu = vector(SR, Uv)
Fu = eta * Fl * uu                       # F^mu_nu u^nu  (= F^{mu nu} u_nu)
a0 = (q / m) * Fu                         # Lorentz acceleration


def along(vec, acc):
    """d/dtau of a state function vec(x, u) along a flow with x' = u, u' = acc."""
    return vector(SR, [sum(diff(vec[k], X[al_]) * uu[al_] for al_ in range(4))
                       + sum(diff(vec[k], Uv[b]) * acc[b] for b in range(4))
                       for k in range(4)])


G = vector(SR, [function('g%d' % i)(*(X + Uv)) for i in range(4)])
eps = var('eps')
acc = a0 + (eps / m) * G                  # ansatz: m a = q F u + tau0 G, eps = tau0
R = m * acc - q * Fu - m * eps * (along(acc, acc) + dot(acc, acc) * uu)   # ALD residual
R1 = R.apply_map(lambda e: diff(e, eps).subs(eps=0))
G_LL = m * (along(a0, a0) + dot(a0, a0) * uu)
ok("ALD residual is O(tau0) with coefficient G - m(adot0 + (a0.a0) u): G is forced",
   all(zero(R.apply_map(lambda e: e.subs(eps=0))[k]) and zero(R1[k] - (G[k] - G_LL[k]))
       for k in range(4)))

T1 = vector(SR, [q * sum(diff(Fu[k], X[al_]) * uu[al_] for al_ in range(4)) for k in range(4)])
T2 = (q**2 / m) * (eta * Fl * eta * Fl * uu)
T3 = (q**2 / m) * dot(Fu, Fu) * uu
ok("G_LL = q (d_a F^{mn}) u^a u_n + (q^2/m) F^{mn} F_{nl} u^l + (q^2/m)(F u)^2 u^m (textbook LL)",
   all(zero(G_LL[k] - (T1 + T2 + T3)[k]) for k in range(4)))
u0sub = sqrt(1 + Uv[1]**2 + Uv[2]**2 + Uv[3]**2)
ok("u.G_LL = 0 on the mass shell u.u = 1 (LL keeps the rest mass)",
   zero(dot(uu, G_LL).subs({Uv[0]: u0sub})))
Fu0 = eta * matrix(SR, 4, 4) * uu
a00 = (q / m) * Fu0
G_LL0 = m * (along(a00, a00) + dot(a00, a00) * uu)
ok("LL force vanishes when F = 0 (no runaway: free motion is inertial)",
   all(zero(e) for e in G_LL0))

c0, c1, c2, c3 = var('c0 c1 c2 c3', domain='real')
sig = var('sig', domain='real')
fp = c0 + c1 * s + c2 * s**2 + c3 * s**3
crit = integrate(exp((sig - s) / tau0) * fp, s, sig, oo) / (m * tau0)
series = sum(tau0**n * diff(fp, s, n) for n in range(4)).subs(s=sig) / m
ok("critical manifold: non-runaway ALD solution = sum_n tau0^n f^(n)/m (cubic f, exact)",
   zero(crit - series))
ok("LL = the n <= 1 terms; the remainder is O(tau0^2)",
   zero((series - (fp + tau0 * diff(fp, s)).subs(s=sig) / m) / tau0**2
        - (diff(fp, s, 2) + tau0 * diff(fp, s, 3)).subs(s=sig) / m))
wpulse = integrate(exp((sig - s) / tau0) * f, s, sig, T) / (m * tau0)
ok("pulse, 0 < s < T: Dirac's solution solves ALD w - tau0 w' = f/m",
   zero((wpulse - tau0 * diff(wpulse, sig) - f.subs(s=sig) / m)))

# ---------------------------------------------------------------------------
print("\n[R4] LL recovers Larmor in synchrotron motion (uniform B along z)")
B, v = var('B v', domain='positive')
gam = 1 / sqrt(1 - v**2)
sub = {Fl[0, 1]: 0, Fl[0, 2]: 0, Fl[0, 3]: 0, Fl[1, 2]: -B, Fl[1, 3]: 0, Fl[2, 3]: 0}
usyn = {Uv[0]: gam, Uv[1]: gam * v, Uv[2]: 0, Uv[3]: 0}
FuS = Fu.subs(sub).subs(usyn)
ok("Lorentz force is q gamma v x B: (F u)^2 = -B^2 gamma^2 v^2 direction -y",
   zero(FuS[2] + B * gam * v) and zero(dot(FuS, FuS) + B**2 * gam**2 * v**2))
FlB = matrix(SR, 4, 4)
FlB[1, 2] = -B
FlB[2, 1] = B
a0B = (q / m) * (eta * FlB * uu)
GLs = (m * (along(a0B, a0B) + dot(a0B, a0B) * uu)).subs(usyn)   # LL in the constant field
dEdt = tau0 * GLs[0] / gam                        # m dgamma/dtau = tau0 G^0, dt = gamma dtau
alab = q * B * v / (gam * m)                      # |a| in the lab, a perpendicular to v
Plien = (2 * q**2 / 3) * gam**6 * (alab**2 - v**2 * alab**2)
ok("dE/dt (LL) = -P (Lienard), with tau0 = 2q^2/(3m)",
   zero((dEdt + Plien).subs(tau0=2 * q**2 / (3 * m))))

# ---------------------------------------------------------------------------
print("\n[R5] Arrow: the sign of tau0 is the T-odd input")
k = function('k')(s)
fe = function('fe')(s)
ALD = lambda hh, ff, t0: diff(hh, s) - ff / m - t0 * diff(hh, s, 2)
krev = -k.subs(s=-s)                               # reversed motion
ferev = fe.subs(s=-s)                              # force profile replayed backwards
lhs = ALD(k, fe, tau0).subs(s=-s)
ok("reversal maps ALD(tau0) at -s to ALD(-tau0) of the reversed motion (advanced)",
   zero(ALD(krev, ferev, -tau0) - lhs))
LLf = lambda ff, t0: (ff + t0 * diff(ff, s)) / m
ok("same for LL: the reversed LL solution obeys LL with -tau0",
   zero(diff(krev, s) - LLf(ferev, -tau0)
        - (diff(k, s) - LLf(fe, tau0)).subs(s=-s)))
t0s = var('t0s', domain='real')
P1 = (-m * t0s * dot(A1, A1)).subs({diff(h, s): 1})
ok("1D radiated power P = -m t0 a.a = m t0 h'^2: at h' = 1, P = m t0 (sign of t0; > 0 iff retarded)",
   zero(P1 - m * t0s))

# ---------------------------------------------------------------------------
print("\n[R6] Numbers (SI, CODATA 2018)")
e_ = 1.602176634e-19
eps0 = 8.8541878128e-12
me = 9.1093837015e-31
cc = 299792458.0
hbar = 1.054571817e-34
t0SI = e_**2 / (6 * pi.n() * eps0 * me * cc**3)
alpha = e_**2 / (4 * pi.n() * eps0 * hbar * cc)
print("  tau0(electron) = %.4e s, 1/alpha = %.4f" % (t0SI, 1 / alpha))
ok("tau0(electron) = 6.27e-24 s", abs(t0SI - 6.266e-24) < 0.005e-24)
lamC = hbar / (me * cc)
ok("c tau0 / reduced Compton wavelength = 2 alpha/3 = %.4e" % (cc * t0SI / lamC),
   abs(cc * t0SI / lamC - 2 * alpha / 3) < 1e-12)
Ecl = me * cc / (e_ * t0SI)              # tau0 eE/(mc) = 1: LL and ALD differ at O(1)
ES = me**2 * cc**3 / (e_ * hbar)         # Schwinger field
print("  E_cl = %.3e V/m, E_Schwinger = %.3e V/m, ratio = %.2f" % (Ecl, ES, Ecl / ES))
ok("E_cl / E_Schwinger = 3/(2 alpha) ~ 206: the paradox regime is quantum",
   abs(Ecl / ES - 3 / (2 * alpha)) < 1e-6 and Ecl / ES > 200)

print("\nAll checks passed.")
