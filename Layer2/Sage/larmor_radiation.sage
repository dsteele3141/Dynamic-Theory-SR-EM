#!/usr/bin/env sage
# larmor_radiation - radiation from an accelerated charge in the recovered Maxwell theory
# Supplementary Materials (SR-EM): step [E7], Sec. S3 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980): the field equations
#   (Eqs 68, 70) and the force density K (p.97), reduced to Maxwell's equations and
#   the Lorentz force in seven_to_four_maxwell.sage (E2), maxwell_source_from_action
#   .sage (E3) and first_law_lorentz_force.sage (E1); the Report does not treat
#   radiation. Standard results checked: Lienard (1898), Wiechert (1900), Larmor (1897).
#
# Claim checked (E7 of the SR-EM project):
#   A. Retarded (Lienard-Wiechert) potentials phi = q/(kappa R), A = phi v/c,
#      kappa = 1 - n.v/c, R = c(t - t_r), solve the recovered vacuum Maxwell
#      equations off the world line: box phi = 0, box A = 0 and the Lorenz gauge,
#      EXACTLY, for an ARBITRARY trajectory r(t_r) in three dimensions (three
#      generic functions; derivatives of the implicit retarded time by the
#      implicit function theorem, then evaluated on the light cone).
#   B. For ANY velocity and acceleration the fields from these potentials are
#      the Lienard-Wiechert fields
#        E = q (n - beta)/(gam^2 kappa^3 R^2) + (q/c) n x ((n - beta) x betadot)/(kappa^3 R),
#      B = n x E (beta = v/c, betadot = a/c); at an instant of rest, Coulomb
#      q n/R^2 plus radiation q n x (n x a)/(c^2 R).
#   C. Larmor: the Poynting flux (E6) of the radiation field of a charge at rest
#      through a sphere is P = 2 q^2 a^2/(3 c^3), independent of R; pattern sin^2.
#   D. Lienard, DERIVED from the flux: the power per unit retarded time
#      dP/dOmega = R^2 kappa S.n of the radiation field of a MOVING charge
#      integrates to (2q^2/3c^3) gam^6 (a^2 - |v x a|^2/c^2):
#      exactly (symbolic) for v parallel to a, gam^6 a^2; numerically for v
#      perpendicular to a (synchrotron), gam^4 a^2, at three speeds; and the
#      formula equals -(2q^2/3c^3) A.A, A^mu the 4-acceleration (invariant).
#   E. Link to classic problem 5 (cp5_radiation_reaction.sage, E8): the Larmor
#      term of the Abraham-Lorentz-Dirac self-force, tau0 = 2q^2/(3mc^3),
#      carries exactly this power; Landau-Lifshitz inherits it.
#   CONTROLS: E0 the retarded q/R without kappa fails box phi = 0; E1 the
#   instantaneous (non-retarded) Coulomb potential of an accelerated charge
#   fails box phi = 0; E2 a charge at rest without acceleration carries no
#   energy flux, and the cross term's flux vanishes as R -> infinity.
#
# Inputs: Maxwell's equations and the Poynting theorem as recovered (E2, E3, E6);
#   the RETARDED solution is chosen (context: the time orientation of the second
#   law, dS = dtau >= 0, problem 3 / S3); no other input.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full().simplify_trig() == 0)


def cross(u, v):
    return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]


def dot(u, v):
    return sum(u[i] * v[i] for i in range(3))


c, q = var('c q', domain='positive')
t, tau = var('t tau', domain='real')
X = list(var('x y z', domain='real'))
r = [function('r%d' % (i + 1))(tau) for i in range(3)]
rd = [diff(e, tau) for e in r]

print("=" * 70)
print("larmor_radiation.sage")
print("=" * 70)

# retarded time tau(t, x): F = c^2 (t - tau)^2 - |x - r(tau)|^2 = 0
Fc = c ** 2 * (t - tau) ** 2 - sum((X[i] - r[i]) ** 2 for i in range(3))
Ftau = diff(Fc, tau)
taud = {w: -diff(Fc, w) / Ftau for w in [t] + X}


def D(G, w):
    """partial derivative at fixed other coordinates, through tau(t, x)"""
    return diff(G, w) + diff(G, tau) * taud[w]


# light cone around the retarded position: x = r + R n, t = tau + R/c
th, ph_ = var('th ph_', domain='real')
Rs = var('Rs', domain='positive')
nvec = [sin(th) * cos(ph_), sin(th) * sin(ph_), cos(th)]
cone = {X[i]: r[i] + Rs * nvec[i] for i in range(3)}
cone[t] = tau + Rs / c


def on_cone(G):
    return G.subs(cone)


R = c * (t - tau)                                     # = |x - r(tau)| on the cone
nn = [(X[i] - r[i]) / R for i in range(3)]
kap = 1 - dot(nn, rd) / c
phi = q / (kap * R)
Avec = [phi * rd[i] / c for i in range(3)]

# ---------------------------------------------------------------------------
print("\n(A) Lienard-Wiechert potentials solve the vacuum equations (generic 3D r(tau))")
ok("implicit retarded time: dtau/dt = 1/kappa on the cone", zero(on_cone(taud[t] - 1 / kap)))


def box(G):
    return D(D(G, t), t) / c ** 2 - sum(D(D(G, w), w) for w in X)


ok("box phi = 0 off the world line (any r(tau) in 3D)", zero(on_cone(box(phi))))
ok("box A_i = 0 off the world line, i = 1, 2, 3", all(zero(on_cone(box(Avec[i]))) for i in range(3)))
ok("Lorenz gauge (1/c) dphi/dt + div A = 0", zero(on_cone(D(phi, t) / c + sum(D(Avec[i], X[i]) for i in range(3)))))

# ---------------------------------------------------------------------------
print("\n(B) Lienard-Wiechert fields for any velocity and acceleration")
vs = list(var('v1 v2 v3', domain='real'))
as_ = list(var('a1 a2 a3', domain='real'))


def kin(G):
    """replace r'' by a, then r' by v (highest derivative first), then go on the cone"""
    G = G.subs({diff(r[i], tau, 2): as_[i] for i in range(3)})
    G = G.subs({diff(r[i], tau): vs[i] for i in range(3)})
    return on_cone(G)


Ef = [-D(phi, X[i]) - D(Avec[i], t) / c for i in range(3)]
Bf = [D(Avec[2], X[1]) - D(Avec[1], X[2]),
      D(Avec[0], X[2]) - D(Avec[2], X[0]),
      D(Avec[1], X[0]) - D(Avec[0], X[1])]
beta = [e / c for e in vs]
bdot = [e / c for e in as_]
kp = 1 - dot(nvec, beta)
g2inv = 1 - dot(beta, beta)
nmb = [nvec[i] - beta[i] for i in range(3)]
rad = cross(nvec, cross(nmb, bdot))
E_LW = [q * nmb[i] * g2inv / (kp ** 3 * Rs ** 2) + q / c * rad[i] / (kp ** 3 * Rs) for i in range(3)]
Ecalc = [kin(e) for e in Ef]
Bcalc = [kin(e) for e in Bf]
ok("E from the potentials = Lienard-Wiechert E (velocity + acceleration fields), any v, a",
   all(zero(Ecalc[i] - E_LW[i]) for i in range(3)))
nxE = cross(nvec, E_LW)
ok("B = n x E, any v, a", all(zero(Bcalc[i] - nxE[i]) for i in range(3)))
rest = {e: 0 for e in vs}
nxnxa = cross(nvec, cross(nvec, as_))
ok("at an instant of rest: E = q n/R^2 + q n x (n x a)/(c^2 R)",
   all(zero(E_LW[i].subs(rest) - (q * nvec[i] / Rs ** 2 + q * nxnxa[i] / (c ** 2 * Rs))) for i in range(3)))

# ---------------------------------------------------------------------------
print("\n(C) Larmor power from the Poynting flux (charge at rest)")
a = var('a', domain='positive')
Erad0 = [q * e / (c ** 2 * Rs) for e in cross(nvec, cross(nvec, [0, 0, a]))]
S0 = [c / (4 * pi) * e for e in cross(Erad0, cross(nvec, Erad0))]
Sr0 = dot(S0, nvec)
ok("radiated intensity dP/dOmega = q^2 a^2 sin^2(th)/(4 pi c^3)",
   zero(Sr0 * Rs ** 2 - q ** 2 * a ** 2 * sin(th) ** 2 / (4 * pi * c ** 3)))
P0 = integrate(integrate(Sr0 * Rs ** 2 * sin(th), th, 0, pi), ph_, 0, 2 * pi)
ok("P = 2 q^2 a^2/(3 c^3), independent of R (Larmor)", zero(P0 - 2 * q ** 2 * a ** 2 / (3 * c ** 3)))

# ---------------------------------------------------------------------------
print("\n(D) Lienard power DERIVED from the flux of a moving charge")
Erad = [q / c * e / (kp ** 3 * Rs) for e in rad]       # radiation (1/R) part of E_LW
Srad = [c / (4 * pi) * e for e in cross(Erad, cross(nvec, Erad))]
dPdO = Rs ** 2 * kp * dot(Srad, nvec)                    # power per unit RETARDED time
lienard = 2 * q ** 2 / (3 * c ** 3) * (dot(as_, as_) - dot(cross(vs, as_), cross(vs, as_)) / c ** 2) \
    / (1 - dot(vs, vs) / c ** 2) ** 3
# (D1) v parallel to a, both along z: exact
bb = var('bb', domain='positive')
assume(bb < 1)
par = {vs[0]: 0, vs[1]: 0, vs[2]: bb * c, as_[0]: 0, as_[1]: 0, as_[2]: a}
dP_par = dPdO.subs(par).simplify_full()
ok("v || a: dP/dOmega = q^2 a^2 sin^2 th/(4 pi c^3 (1 - beta cos th)^5)",
   zero(dP_par - q ** 2 * a ** 2 * sin(th) ** 2 / (4 * pi * c ** 3 * (1 - bb * cos(th)) ** 5)))
P_par = 2 * pi * integrate(q ** 2 * a ** 2 * sin(th) ** 3 / (4 * pi * c ** 3 * (1 - bb * cos(th)) ** 5), th, 0, pi)
ok("v || a: integrated power = (2q^2/3c^3) gam^6 a^2 = Lienard (exact)",
   zero(P_par - lienard.subs(par)))
# (D2) v perpendicular to a (synchrotron): numerical double integral at three speeds
exec(r'''
import math
from scipy.integrate import dblquad
def synch_power(b, f):
    """integrate f(th, ph) sin th over the sphere"""
    val, err = dblquad(lambda th_, ph__: f(th_, ph__) * math.sin(th_), 0.0, 2.0 * math.pi,
                       lambda _: 0.0, lambda _: math.pi, epsabs=1e-13, epsrel=1e-11)
    return val
''', globals())
okD2 = True
for b in [QQ(1) / 10, QQ(1) / 2, QQ(9) / 10]:
    perp = {vs[0]: b, vs[1]: 0, vs[2]: 0, as_[0]: 0, as_[1]: 0, as_[2]: 1, c: 1, q: 1, Rs: 1}
    f = fast_callable(dPdO.subs(perp), vars=[th, ph_], domain=RDF)
    num = synch_power(float(b), lambda u, w: f(u, w))
    exact = float(lienard.subs(perp))
    print("    beta = %s: flux integral %.12f, Lienard gam^4 a^2 2/3 = %.12f" % (b, num, exact))
    okD2 = okD2 and abs(num / exact - 1) < 1e-8
ok("v perp a (synchrotron): flux integral = Lienard (2q^2/3c^3) gam^4 a^2 at beta = 0.1, 0.5, 0.9 (rel. 1e-8)", okD2)
# covariant form
U = [c / sqrt(1 - dot(vs, vs) / c ** 2)] + [e / sqrt(1 - dot(vs, vs) / c ** 2) for e in vs]
gam = 1 / sqrt(1 - dot(vs, vs) / c ** 2)
Dv = lambda G: sum(diff(G, vs[i]) * as_[i] for i in range(3))
A4 = [gam * Dv(e) for e in U]
AA = A4[0] ** 2 - sum(A4[i] ** 2 for i in range(1, 4))
ok("U.A = 0 (4-acceleration orthogonal to 4-velocity)",
   zero(U[0] * A4[0] - sum(U[i] * A4[i] for i in range(1, 4))))
ok("Lienard = -(2q^2/3c^3) A.A (Lorentz invariant)", zero(lienard + 2 * q ** 2 / (3 * c ** 3) * AA))
ok("v = 0: Lienard reduces to Larmor", zero(lienard.subs(rest) - 2 * q ** 2 * dot(as_, as_) / (3 * c ** 3)))

# ---------------------------------------------------------------------------
print("\n(E) Link to the radiation-reaction force (classic problem 5, E8)")
m = var('m', domain='positive')
tau0 = 2 * q ** 2 / (3 * m * c ** 3)
ok("power of the ALD/LL Larmor term m tau0 (-A.A), tau0 = 2q^2/(3mc^3), equals the Lienard power",
   zero(-m * tau0 * AA - lienard))

# ---------------------------------------------------------------------------
print("\n(F) CONTROLS")
ok("E0 retarded q/R WITHOUT the Lienard factor kappa fails box phi = 0 (the A-checks are not vacuous)",
   not zero(on_cone(box(q / R))))
al = var('al', domain='positive')
phi_inst = q / sqrt(X[0] ** 2 + X[1] ** 2 + (X[2] - al * t ** 2 / 2) ** 2)
box_inst = diff(phi_inst, t, 2) / c ** 2 - sum(diff(phi_inst, w, 2) for w in X)
pt = {X[0]: 1, X[1]: 0, X[2]: 0, t: 1, al: 1, c: 1, q: 1}
ok("E1 instantaneous Coulomb potential of an accelerated charge: box phi != 0",
   N(box_inst.subs(pt)) != 0)
Ecoul = [q * nvec[i] / Rs ** 2 for i in range(3)]
ok("E2 charge at rest, no acceleration: B = 0, so no energy flux; the cross-term flux "
   "(Coulomb x radiation) vanishes as R -> infinity",
   all(zero(Bcalc[i].subs(rest).subs({e: 0 for e in as_})) for i in range(3))
   and zero(limit(Rs ** 2 * dot(cross(Ecoul, cross(nvec, Erad0)), nvec) * c / (4 * pi), Rs=oo)))

print("\nAll checks passed.")
