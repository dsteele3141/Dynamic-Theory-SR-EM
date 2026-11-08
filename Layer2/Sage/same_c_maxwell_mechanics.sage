#!/usr/bin/env sage
# same_c_maxwell_mechanics - one c for light, the Lorentz force, phi and the metric
# Supplementary Materials (SR-EM): step [E4], Sec. S3 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eq (17) (arc length
#   ds = q0dot dt = c dt, "where q0dot = c is the unique velocity appearing in the
#   integrating factor of the second postulate"), Eqs (18)-(19) (x0 = ct), the
#   field equations (68)-(70) in x0 = ict, p.97 (force density). Book (Williams 2011)
#   Eqs 5.110-5.120 (phi = sqrt(1 - v^2/c^2) derived from the Lorentzian metric).
#
# Claim checked (E4 of the SR-EM project): the c in the reduced Maxwell equations
# (light speed), the c in the Lorentz force (the Weber-Kohlrausch ratio of
# electrostatic to electromagnetic units), the c in phi (the limiting speed of
# particles) and the c of the stability metric are ONE constant. In Maxwell +
# Newton these equalities are empirical; in DT there is no slot for a second
# constant, because the field F = dA and the particle both live on the one metric
# whose arc length is measured by the integrating factor's c (Report Eq 17).
#   A. One metric: with x0 = ict the Euclidean sum dx_j dx_j = dx^2 - c^2 dt^2, and
#      the field operator d/dx0 = -(i/c) d/dt of E2/E3; the reduced field equations in
#      Lorenz gauge are box A = -(4 pi/c) J with box = the metric's d'Alembertian;
#      plane waves travel at exactly c. 5D: modes along the mass axis have
#      omega = c sqrt(k^2 + a0^2 kappa^2), group speed < c: a0 adds no second speed.
#   B. phi = dtau/dt = sqrt(1 - v^2/c^2) is the arc-length ratio of the same metric;
#      a charge accelerated by E1's force qE tends to exactly this c.
#   C. The Lorentz force of E1 in this convention is q(E + v x B/c): its c (Weber's
#      constant) is the c of x0 = ict. Two parallel moving line charges: the
#      magnetic force cancels the electric force by the factor (1 - v^2/c^2) required
#      by the Lorentz transformation with the metric c.
#   D. CONTROLS (c_em != c_mech): the wave operator is invariant only under boosts
#      with c_em, the particle interval only under boosts with c_mech, so the
#      combined theory has a common symmetry group iff c_em = c_mech; the field of a
#      uniformly moving charge (boosted Coulomb) solves the field equations only with
#      the boost built from c_em and is real only for v < c_em, so a particle with
#      c_em < v < c_mech would have no bound field (vacuum Cherenkov); the line-charge
#      force fails with a Weber constant != c.
#
# Inputs: IDENTIFICATION A_j = EM potential on the same manifold (Weyl; as in E1);
#   the arc length measured by c (Report Eq 17; a named identification of Layer 1).
#   That c is CONSTANT is derived elsewhere (Williams 1997, MPLA 12, 2725), not here.
# NOT here: the Lorentz group as the isometry group (S1); relativistic dynamics (S2).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


c, a0, m, q = var('c a0 m q', domain='positive')
t, y1, y2, y3, gm = var('t y1 y2 y3 gm', domain='real')
sp = [y1, y2, y3]


def d(f, j):
    if j == 0:
        return -I / c * diff(f, t)
    if j == 4:
        return a0 * diff(f, gm)
    return diff(f, sp[j - 1])


print("=" * 70)
print("same_c_maxwell_mechanics.sage")
print("=" * 70)

print("\n(A) One metric, one c: field equations and light speed")
dt_, dx1, dx2, dx3 = var('dt dx1 dx2 dx3')
dX = [I * c * dt_, dx1, dx2, dx3]
ok("x0 = ict (Report Eq 19 with the i of Eqs 68-70): dx_j dx_j = dx^2 - c^2 dt^2 = -ds^2, ds = c dt at rest (Eq 17)",
   zero(sum(e ** 2 for e in dX) - (dx1 ** 2 + dx2 ** 2 + dx3 ** 2 - c ** 2 * dt_ ** 2)))
f = function('f')(t, y1, y2, y3, gm)
ok("d/dx0 with x0 = ict is -(i/c) d/dt: the operator used in the field equations (E2, E3)",
   zero(d(f, 0) - diff(f, t) / (I * c)))
box4 = lambda g: sum(d(d(g, j), j) for j in range(4))
ok("sum_j d_j d_j (j = 0..3) = laplacian - (1/c^2) d_t^2: the metric's d'Alembertian",
   zero(box4(f) - (sum(diff(f, s, 2) for s in sp) - diff(f, t, 2) / c ** 2)))
A = [function('A%d' % j)(t, y1, y2, y3) for j in range(4)]
Fm = matrix(SR, 4, 4, lambda j, k: d(A[k], j) - d(A[j], k))
divA = sum(d(A[k], k) for k in range(4))
ok("d_k F_jk = -box A_j + d_j(d_k A_k): in Lorenz gauge the reduced equations are box A = -(4 pi/c) J",
   all(zero(sum(d(Fm[j, k], k) for k in range(4)) - (-box4(A[j]) + d(divA, j))) for j in range(4)))
k, w, kap = var('k w kap', domain='positive')
pw = exp(I * (k * y1 - w * t))
ok("plane wave solves box = 0 iff omega = c k: light travels at the metric's c",
   zero((box4(pw) / pw).subs(w=c * k)) and not zero(box4(pw) / pw))
pw5 = exp(I * (k * y1 + kap * gm - w * t))
box5 = lambda g: sum(d(d(g, j), j) for j in range(5))
w5 = c * sqrt(k ** 2 + a0 ** 2 * kap ** 2)
ok("5D: a mode along the mass axis has omega = c sqrt(k^2 + a0^2 kappa^2)", zero((box5(pw5) / pw5).subs(w=w5)))
vg = diff(w5, k)
ok("its group speed c k / sqrt(k^2 + a0^2 kappa^2) < c: the mass axis adds no second speed",
   zero(vg - c * k / sqrt(k ** 2 + a0 ** 2 * kap ** 2)) and bool(vg ** 2 - c ** 2 < 0))

print("\n(B) phi is the arc-length ratio of the same metric; c is the particle speed limit")
v = var('v', domain='positive')
ds2 = (c ** 2 * dt_ ** 2 - (v * dt_) ** 2)
ok("dx = v dt: ds = c dt sqrt(1 - v^2/c^2), so phi = dtau/dt = sqrt(1 - v^2/c^2) (Book 5.110-5.120)",
   zero(ds2 - (c * dt_ * sqrt(1 - v ** 2 / c ** 2)) ** 2))
E0, T = var('E0 T', domain='positive')
vt = q * E0 * T / sqrt(m ** 2 + (q * E0 * T / c) ** 2)
p = m * vt / sqrt(1 - vt ** 2 / c ** 2)
ok("charge in uniform E (E1's force qE, p = m v/phi): p = qE t, v -> c as t -> oo",
   zero(p - q * E0 * T) and bool(limit(vt, T=oo) == c))

print("\n(C) The c in the Lorentz force is the c of x0 = ict (Weber's constant)")
E = [function('E%d' % a)(t, y1, y2, y3) for a in (1, 2, 3)]
B = [function('B%d' % a)(t, y1, y2, y3) for a in (1, 2, 3)]
vx = list(var('v1 v2 v3', domain='real'))
F = matrix(SR, 4, 4, 0)
for a in range(3):
    F[0, a + 1] = I * E[a]
    F[a + 1, 0] = -I * E[a]
F[1, 2], F[2, 1] = B[2], -B[2]
F[1, 3], F[3, 1] = -B[1], B[1]
F[2, 3], F[3, 2] = B[0], -B[0]
u = [I * c] + vx                                     # dx_j/dt with x0 = ict
vxB = [vx[1] * B[2] - vx[2] * B[1], vx[2] * B[0] - vx[0] * B[2], vx[0] * B[1] - vx[1] * B[0]]
ok("(q/c) F_ak dx_k/dt = q(E + v x B/c): the 1/c of the magnetic force comes from x0 = ict",
   all(zero(q / c * sum(F[a + 1, kk] * u[kk] for kk in range(4)) - q * (E[a] + vxB[a] / c)) for a in range(3)))
lam, r = var('lam r', domain='positive')


def line_force(cw, cb):
    # two parallel line charges, density lam (lab), both moving at v along the line.
    # Gauss: E = 2 lam/r; Ampere with Weber constant cw: 2 pi r B = (4 pi/cw) lam v;
    # force per unit lab length on the second line: lam (E - v B/cw)
    Er = 2 * lam / r
    Br = 2 * lam * v / (cw * r)
    flab = lam * (Er - v * Br / cw)
    # rest frame: density lam/G, Coulomb force per unit rest length 2 (lam/G)^2/r;
    # transverse force /G, per unit lab length x G (contraction): boost built from cb
    G = 1 / sqrt(1 - v ** 2 / cb ** 2)
    frel = 2 * (lam / G) ** 2 / r
    return flab, frel


fl, fr = line_force(c, c)
ok("moving line charges: lam(E - vB/c) = (2 lam^2/r)(1 - v^2/c^2) = the Lorentz-transformed Coulomb force",
   zero(fl - fr) and zero(fl - 2 * lam ** 2 / r * (1 - v ** 2 / c ** 2)))

print("\n(D) CONTROLS: a second constant c_em != c_mech")
ce, cm, cb = var('ce cm cb', domain='positive')
dt2, dx = var('dt2 dx')


def boost_interval(cint, cboost):
    G = 1 / sqrt(1 - v ** 2 / cboost ** 2)
    dtp = G * (dt2 - v * dx / cboost ** 2)
    dxp = G * (dx - v * dt2)
    return (cint ** 2 * dtp ** 2 - dxp ** 2) - (cint ** 2 * dt2 ** 2 - dx ** 2)


ok("the particle interval c_m^2 dt^2 - dx^2 is boost invariant iff the boost uses c_m",
   zero(boost_interval(cm, cm)) and not zero(boost_interval(cm, ce)))
ok("the wave operator (dual form c_e^2 dt^2 - dx^2) is boost invariant iff the boost uses c_e",
   zero(boost_interval(ce, ce)) and not zero(boost_interval(ce, cm)))
ok("so fields and particles share one symmetry group iff c_e = c_m",
   zero(boost_interval(ce, cm).subs(ce=cm)))
x, y, z = var('x y z', domain='real')


def boosted_coulomb(cboost):
    G = 1 / sqrt(1 - v ** 2 / cboost ** 2)
    return q * G / sqrt(G ** 2 * (x - v * t) ** 2 + y ** 2 + z ** 2)


box_e = lambda g: diff(g, x, 2) + diff(g, y, 2) + diff(g, z, 2) - diff(g, t, 2) / ce ** 2
ok("field of a uniformly moving charge (boosted Coulomb) solves the c_e wave equation only with the c_e boost",
   zero(box_e(boosted_coulomb(ce))) and not zero(box_e(boosted_coulomb(cm))))
ok("and is real only for v < c_e: a charge with c_e < v < c_m would have no bound field (vacuum Cherenkov)",
   bool((1 - v ** 2 / ce ** 2).subs(v=2 * ce) < 0))
fl2, fr2 = line_force(ce, cm)
ok("line charges with Weber constant c_e != c_m: magnetic and transformed Coulomb forces disagree",
   not zero(fl2 - fr2) and zero((fl2 - fr2).subs(ce=cm)))

print("\nAll checks passed.")
