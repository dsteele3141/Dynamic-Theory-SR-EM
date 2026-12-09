#!/usr/bin/env sage
# poynting_theorem - energy and momentum conservation of the recovered Maxwell field
# Supplementary Materials (SR-EM): step [E6], Sec. S3 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Sec. III: the 5D
#   energy-momentum tensor T (checked in energy_momentum_tensor.sage, U2: T_00 =
#   energy density, T_01 = Poynting flow at V = 0) and p.97: K = Div T (checked in
#   force_density.sage and first_law_lorentz_force.sage [D]).
#
# Claim checked (E6 of the SR-EM project). With the Maxwell equations recovered in
# E2/E3 (Gaussian units), the field's energy and momentum are conserved together
# with the charges':
#   A. Energy (Poynting's theorem): du/dt + div S = -J.E, with
#      u = (E^2 + B^2)/8pi, S = (c/4pi) E x B: the field loses exactly the work
#      the Lorentz force does on the charges (E1's power qE.v, summed).
#   B. Momentum: dg_i/dt - d_j sigma_ij = -(rho E + J x B/c)_i, with
#      g = S/c^2 and the Maxwell stress sigma_ij = (1/4pi)(E_i E_j + B_i B_j
#      - delta_ij (E^2 + B^2)/2): the field loses exactly the Lorentz force density.
#   C. Covariant form: d_nu T^{mu nu} = -(1/c) F^mu_nu J^nu with
#      T^{mu nu} = (1/4pi)(F^mu_a F^{a nu} + (1/4) eta^{mu nu} F_ab F^ab); its
#      components are u, S/c and -sigma, and it is traceless and symmetric.
#   D. Plane wave: S = c u n and |g| c = u, i.e. light carries momentum
#      p = E/c, the m = 0 case of S2's E^2 = (pc)^2 + (mc^2)^2; radiation
#      pressure on an absorber = u.
#   CONTROLS: E1 dropping the displacement current breaks the energy balance;
#   E2 a wrong stress sign breaks the momentum balance.
#
# Inputs: Maxwell's equations as recovered (E2, E3); no new input. The sources
#   are defined BY the inhomogeneous equations, so A-C are identities.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


c = var('c', domain='positive')
t = var('t', domain='real')
X = list(var('x1 x2 x3', domain='real'))
idx = range(3)


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def dot(a, b):
    return sum(a[i] * b[i] for i in idx)


def div(F):
    return sum(diff(F[i], X[i]) for i in idx)


def curl(F):
    return [diff(F[2], X[1]) - diff(F[1], X[2]),
            diff(F[0], X[2]) - diff(F[2], X[0]),
            diff(F[1], X[0]) - diff(F[0], X[1])]


print("=" * 70)
print("poynting_theorem.sage")
print("=" * 70)

# fields from potentials: the homogeneous equations hold identically
Phi = function('Phi')(t, *X)
Av = [function('A%d' % (a + 1))(t, *X) for a in idx]
E = [-diff(Phi, X[a]) - diff(Av[a], t) / c for a in idx]
B = curl(Av)
ok("homogeneous Maxwell hold identically: div B = 0, curl E + (1/c) dB/dt = 0",
   zero(div(B)) and all(zero(curl(E)[a] + diff(B[a], t) / c) for a in idx))
# sources defined by the inhomogeneous equations (E3, Gaussian units)
rho = div(E) / (4 * pi)
J = [c / (4 * pi) * (curl(B)[a] - diff(E[a], t) / c) for a in idx]
ok("charge conservation follows: d rho/dt + div J = 0", zero(diff(rho, t) + div(J)))

# ---------------------------------------------------------------------------
print("\n(A) Energy: Poynting's theorem")
u = (dot(E, E) + dot(B, B)) / (8 * pi)
S = [c / (4 * pi) * x for x in cross(E, B)]
ok("du/dt + div S = -J.E (field energy lost = work done on the charges)",
   zero(diff(u, t) + div(S) + dot(J, E)))

# ---------------------------------------------------------------------------
print("\n(B) Momentum: Maxwell stress")
g = [x / c ** 2 for x in S]
sig = [[(E[i] * E[j] + B[i] * B[j] - (1 if i == j else 0) * (dot(E, E) + dot(B, B)) / 2) / (4 * pi)
        for j in idx] for i in idx]
fL = [rho * E[i] + cross(J, B)[i] / c for i in idx]
ok("dg/dt - div sigma = -(rho E + J x B/c) (field momentum lost = Lorentz force density)",
   all(zero(diff(g[i], t) - sum(diff(sig[i][j], X[j]) for j in idx) + fL[i]) for i in idx))

# ---------------------------------------------------------------------------
print("\n(C) Covariant form, metric (+,-,-,-), x0 = ct")
eta = diagonal_matrix(QQ, [1, -1, -1, -1])
crd = [None] + X


def d4(f, j):
    return diff(f, t) / c if j == 0 else diff(f, crd[j])


Alow = [Phi] + [-Av[a] for a in idx]
Flow = matrix(SR, 4, 4, lambda j, k: d4(Alow[k], j) - d4(Alow[j], k))
Fup = eta * Flow * eta
Fmix = eta * Flow                                   # F^mu_nu
FF = sum(Flow[a, b] * Fup[a, b] for a in range(4) for b in range(4))
ok("F_ab F^ab = 2 (B^2 - E^2)", zero(FF - 2 * (dot(B, B) - dot(E, E))))
T = matrix(SR, 4, 4, lambda mu, nu: (sum(Fmix[mu, a] * Fup[a, nu] for a in range(4))
                                      + QQ(1) / 4 * eta[mu, nu] * FF) / (4 * pi))
# Jackson's Theta^{mu nu}: T^00 = +u in (+,-,-,-)
ok("T^00 = u, T^0i = S_i/c, T^ij = -sigma_ij",
   zero(T[0, 0] - u) and all(zero(T[0, i + 1] - S[i] / c) for i in idx)
   and all(zero(T[i + 1, j + 1] + sig[i][j]) for i in idx for j in idx))
ok("T symmetric and traceless (eta_mu_nu T^mu_nu = 0: massless field)",
   all(zero(T[a, b] - T[b, a]) for a in range(4) for b in range(4))
   and zero(sum(eta[a, a] * T[a, a] for a in range(4))))
Jup = [c * rho] + J
divT = [sum(d4(T[mu, nu], nu) for nu in range(4)) for mu in range(4)]
force = [-sum(Fmix[mu, nu] * Jup[nu] for nu in range(4)) / c for mu in range(4)]
ok("d_nu T^{mu nu} = -(1/c) F^mu_nu J^nu (all four components)",
   all(zero(divT[mu] - force[mu]) for mu in range(4)))

# ---------------------------------------------------------------------------
print("\n(D) Plane wave: light carries momentum E/c")
E0, k = var('E0 k', domain='positive')
ph = k * (X[2] - c * t)
Ew = [E0 * cos(ph), 0, 0]
Bw = [0, E0 * cos(ph), 0]
uw = (dot(Ew, Ew) + dot(Bw, Bw)) / (8 * pi)
Sw = [c / (4 * pi) * x for x in cross(Ew, Bw)]
ok("S = c u z-hat (energy flows at c along k)", zero(Sw[2] - c * uw) and zero(Sw[0]) and zero(Sw[1]))
ok("|g| c = u: momentum = energy/c (the m = 0 case of E^2 = (pc)^2 + (mc^2)^2)",
   zero(Sw[2] / c ** 2 * c - uw))
sigw = [[(Ew[i] * Ew[j] + Bw[i] * Bw[j] - (1 if i == j else 0) * (dot(Ew, Ew) + dot(Bw, Bw)) / 2) / (4 * pi)
         for j in idx] for i in idx]
ok("momentum flux -sigma_zz = u: radiation pressure on a perfect absorber equals u",
   zero(-sigw[2][2] - uw))

# ---------------------------------------------------------------------------
print("\n(E) CONTROLS")
Jnd = [c / (4 * pi) * curl(B)[a] for a in idx]          # no displacement current
ok("E1 without the displacement current du/dt + div S != -J.E",
   not zero(diff(u, t) + div(S) + dot(Jnd, E)))
sigbad = [[-sig[i][j] for j in idx] for i in idx]
ok("E2 with the wrong stress sign the momentum balance fails",
   not zero(diff(g[0], t) - sum(diff(sigbad[0][j], X[j]) for j in idx) + fL[0]))

print("\nAll checks passed.")
