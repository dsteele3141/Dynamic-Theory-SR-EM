#!/usr/bin/env sage
# lorentz_group_covariance - the isometries of the near-equilibrium metric, and the
# Supplementary Materials (SR-EM): step [S1], Sec. S4 (code index: Sec. S8).
# covariance of Maxwell's equations and the Lorentz force under them
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eqs (17)-(19) and p.38
#   ("This metric obviously reduces, in the Euclidean limit of constant coefficients,
#   to the metric of Minkowski's space-time manifold"), p.62 (the rigorous
#   development from the metric "only duplicates Einstein's ... will not be done
#   here"), Eq (60) (5D Minkowski-type manifold), Eqs (68)-(70), p.97, Eqs (112)-(115)
#   (5D Lorentz transformations x'_j = L_jk x_k).
#
# Claim checked (S1 of the SR-EM project): the step the Report defers.
#   A. Constant coefficients: a constant stability form of signature (+,-,-,-) (forced
#      by T1.6), cross terms h_0a included (Report Eq 18), is brought to the Minkowski
#      form c^2 dt^2 - dx^2 by a linear change of coordinates (shown for the t-x block).
#   B. Isometries: for a constant metric the Killing equations force d d xi = 0
#      (identity, any smooth xi), so every Killing field is affine, xi = a + omega x,
#      with eta.omega antisymmetric: 4 translations + 6 Lorentz generators (3
#      rotations, 3 boosts), closing into the Poincare algebra. Exponentiating the
#      boost generator gives the standard boost with the metric's c (v = c tanh theta).
#      5D: the Minkowski-type metric of Eq 60 has so(1,4) (10 generators); the
#      generators that leave the mass axis alone (d/dgamma = 0, E2) are exactly so(1,3).
#   C. Covariance in the Report's convention (x0 = ict, L complex orthogonal, L^T L = 1):
#      for A'(x') = L A(x), the field is F' = L F L^T and d'_k F'_jk = L_jk d_l F_kl, so
#      the source equations hold in every frame if J' = L J; the Bianchi identities hold
#      identically; E and B transform by the textbook rules (E'_par = E_par,
#      E'_perp = G(E + v x B/c)_perp, ...), E^2 - B^2 and E.B are invariant; the force
#      density (1/c) F J and the particle law m du/dtau = (q/c) F u are covariant.
#   D. CONTROL: under a Galilean boost the d'Alembertian acquires cross terms (Maxwell
#      is not Galilean covariant) while Newton's second law is: the Lorentz group, not
#      the Galilean group, is the symmetry of the combined theory.
#
# Inputs: near equilibrium (constant coefficients; CONTEXT, Report p.38); the
#   stability form as a metric and arc length by c (IDENTIFICATIONS, Layer 1).
# NOT here: relativistic dynamics (S2), kinematics (S3).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


def zmat(M):
    return all(zero(e) for e in M.list())


c = var('c', domain='positive')
print("=" * 70)
print("lorentz_group_covariance.sage")
print("=" * 70)

print("\n(A) Constant coefficients -> Minkowski form (cross term included)")
h00, h01, h11 = var('h00 h01 h11', domain='real')
assume(h00 > 0)
assume(h01 ** 2 + h00 * h11 > 0)                 # Lorentzian: det = -(h01^2 + h00 h11) < 0
H = matrix(SR, [[h00, h01], [h01, -h11]])        # form in (t, x): h00 dt^2 + 2 h01 dt dx - h11 dx^2
# new coords: t = (c/sqrt(h00)) T - (h01/h00) x , x = s X with s = sqrt(h00/(h01^2 + h00 h11))
sc = sqrt(h00 / (h01 ** 2 + h00 * h11))
P = matrix(SR, [[c / sqrt(h00), -h01 / h00 * sc], [0, sc]])
ok("P^T H P = diag(c^2, -1): constant stability form = Minkowski metric after a linear change",
   zmat(P.T * H * P - diagonal_matrix(SR, [c ** 2, -1])))

print("\n(B) Isometries = Poincare group")
X = list(var('t x y z', domain='real'))
eta = diagonal_matrix(SR, [c ** 2, -1, -1, -1])
xi_up = [function('xi%d' % j)(*X) for j in range(4)]
xi = [sum(eta[j, l] * xi_up[l] for l in range(4)) for j in range(4)]     # lowered (eta constant)
K = [[diff(xi[k], X[j]) + diff(xi[j], X[k]) for k in range(4)] for j in range(4)]
ok("identity: d_j d_k xi_l = (d_j K_kl + d_k K_jl - d_l K_jk)/2 for ANY smooth xi (constant metric)",
   all(zero(diff(xi[l], X[j], X[k]) - (diff(K[k][l], X[j]) + diff(K[j][l], X[k]) - diff(K[j][k], X[l])) / 2)
       for j in range(4) for k in range(4) for l in range(4)))
print("  -> Killing (K = 0) forces d d xi = 0: every Killing field is affine, xi = a + omega x")
om = matrix(SR, 4, 4, lambda j, k: var('w%d%d' % (j, k)))
Kl = eta * om + (eta * om).T                    # Killing condition on the linear part
eqs = [e == 0 for e in Kl.list()]
sol = solve(eqs, om.list(), solution_dict=True)
free = set()
for s in sol:
    for v in s.values():
        free |= set(v.variables())
free -= {c}
ok("linear part: eta.omega antisymmetric -> 6 free parameters (3 rotations + 3 boosts); with a: 10",
   len(free) == 6)
gens = []
for (j, k) in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]:
    Am = matrix(SR, 4, 4, 0)
    Am[j, k], Am[k, j] = 1, -1                  # antisymmetric lowered part
    gens.append(eta.inverse() * Am)
ok("each generator satisfies omega^T eta + eta omega = 0", all(zmat(g.T * eta + eta * g) for g in gens))
ok("they close: [g_i, g_j] lies in their span (Lorentz algebra so(1,3))",
   all((matrix(QQ, [list((g.subs(c=1)).list()) for g in gens] + [list((gi * gj - gj * gi).subs(c=1).list())]).rank()
        == 6) for gi in gens for gj in gens))
th = var('th', domain='real')
Kx = c * gens[0]                                 # c K_x squares to 1 on the t-x block
Bt = matrix(SR, [[cosh(th), sinh(th) / c, 0, 0], [c * sinh(th), cosh(th), 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
ok("exp(theta c K_x) = boost t' = cosh th t + sinh th x/c, x' = c sinh th t + cosh th x (v = c tanh th): dB/dth = K B, B(0) = 1",
   zmat(diff(Bt, th) - Kx * Bt) and zmat(Bt.subs(th=0) - 1) and zmat(Bt.T * eta * Bt - eta))
eta5 = diagonal_matrix(SR, [1, -1, -1, -1, -1])
om5 = matrix(SR, 5, 5, lambda j, k: var('u%d%d' % (j, k)))
M5 = eta5 * om5 + (eta5 * om5).T
sol5 = solve([e == 0 for e in M5.list()], om5.list(), solution_dict=True)[0]
free5 = set()
for v in sol5.values():
    free5 |= set(v.variables())
ok("5D (Eq 60): the Minkowski-type metric has 10 generators, so(1,4)", len(free5) == 10)
sol5b = solve([e == 0 for e in M5.list()] + [om5[j, 4] == 0 for j in range(5)] + [om5[4, j] == 0 for j in range(5)],
              om5.list(), solution_dict=True)[0]
free5b = set()
for v in sol5b.values():
    free5b |= set(v.variables())
ok("those that leave the mass axis alone (no mixing with x4): 6 = so(1,3)", len(free5b) == 6)

print("\n(C) Covariance of Maxwell and the Lorentz force (x0 = ict, L^T L = 1)")
s = var('s', domain='real')
G = (1 + s ** 2) / (1 - s ** 2)                  # rational boost: G^2 - (bG)^2 = 1
bG = 2 * s / (1 - s ** 2)
beta = bG / G
L4 = matrix(SR, [[G, -I * bG, 0, 0], [I * bG, G, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
ok("L (boost along x, x0 = ict) is complex orthogonal: L^T L = 1", zmat(L4.T * L4 - 1))
tp, xp, yp, zp = var('tp xp yp zp', domain='real')
y = X                                            # unprimed coords (t, x, y, z)
# inverse map x(x'): x0 = G(x0' + i bG x1'), x1 = G(x1' - i bG x0'), with x0 = ict
inv = {X[0]: G * tp + bG * xp / c, X[1]: G * xp + bG * c * tp, X[2]: yp, X[3]: zp}
Aun = [function('A%d' % j)(*X) for j in range(4)]


def dU(f, j):
    return -I / c * diff(f, X[0]) if j == 0 else diff(f, X[j])


Xp = [tp, xp, yp, zp]


def dP(f, j):
    return -I / c * diff(f, tp) if j == 0 else diff(f, Xp[j])


F = matrix(SR, 4, 4, lambda j, k: dU(Aun[k], j) - dU(Aun[j], k))
Ap = [sum(L4[j, k] * Aun[k].subs(inv) for k in range(4)) for j in range(4)]
Fp = matrix(SR, 4, 4, lambda j, k: dP(Ap[k], j) - dP(Ap[j], k))
ok("F'(x') = L F(x) L^T: the field strength is a tensor", zmat(Fp - L4 * F.subs(inv) * L4.T))
divF = [sum(dU(F[j, k], k) for k in range(4)) for j in range(4)]
divFp = [sum(dP(Fp[j, k], k) for k in range(4)) for j in range(4)]
ok("d'_k F'_jk = L_jk d_l F_kl: the source equations hold in every frame with J' = L J",
   all(zero(divFp[j] - sum(L4[j, k] * divF[k].subs(inv) for k in range(4))) for j in range(4)))
ok("Bianchi identities d_j F'_kl + cyclic = 0 in the new frame (identically)",
   all(zero(dP(Fp[k, l], j) + dP(Fp[l, j], k) + dP(Fp[j, k], l))
       for j in range(4) for k in range(4) for l in range(4)))
E = list(var('E1 E2 E3'))
B = list(var('B1 B2 B3'))


def Fm(E, B):
    M = matrix(SR, 4, 4, 0)
    for a in range(3):
        M[0, a + 1], M[a + 1, 0] = I * E[a], -I * E[a]
    M[1, 2], M[2, 1] = B[2], -B[2]
    M[1, 3], M[3, 1] = -B[1], B[1]
    M[2, 3], M[3, 2] = B[0], -B[0]
    return M


Fn = L4 * Fm(E, B) * L4.T
Ep = [-I * Fn[0, a + 1] for a in range(3)]
Bp = [Fn[2, 3], -Fn[1, 3], Fn[1, 2]]
vv = [beta * c, 0, 0]
vxB = [vv[1] * B[2] - vv[2] * B[1], vv[2] * B[0] - vv[0] * B[2], vv[0] * B[1] - vv[1] * B[0]]
vxE = [vv[1] * E[2] - vv[2] * E[1], vv[2] * E[0] - vv[0] * E[2], vv[0] * E[1] - vv[1] * E[0]]
ok("E'_par = E_par, E'_perp = G (E + v x B/c)_perp (frame moving at v = beta c along x)",
   zero(Ep[0] - E[0]) and all(zero(Ep[a] - G * (E[a] + vxB[a] / c)) for a in (1, 2)))
ok("B'_par = B_par, B'_perp = G (B - v x E/c)_perp",
   zero(Bp[0] - B[0]) and all(zero(Bp[a] - G * (B[a] - vxE[a] / c)) for a in (1, 2)))
dot = lambda a, b: sum(a[i] * b[i] for i in range(3))
ok("invariants: E^2 - B^2 and E.B unchanged",
   zero(dot(Ep, Ep) - dot(Bp, Bp) - dot(E, E) + dot(B, B)) and zero(dot(Ep, Bp) - dot(E, B)))
Jv = vector(SR, list(var('j0 j1 j2 j3')))
ok("force density (1/c) F J (p.97, 4D part) is a vector: (L F L^T)(L J) = L (F J)",
   zmat(matrix((L4 * Fm(E, B) * L4.T) * (L4 * Jv) - L4 * (Fm(E, B) * Jv))))
u = vector(SR, [I * c * var('gu')] + list(var('ua ub uc')))
ok("particle: u_j u_j is invariant (dtau invariant), so m du/dtau = (q/c) F u holds in every frame",
   zero((L4 * u).dot_product(L4 * u) - u.dot_product(u)))

print("\n(D) CONTROL: Galilean boosts")
v, m = var('v m', domain='positive')
f = function('f')
tG, xG = var('tG xG', domain='real')
box = lambda h, T, Xc: diff(h, Xc, 2) - diff(h, T, 2) / c ** 2
kk = var('kk', domain='positive')
wave = exp(I * kk * (xG - c * tG))               # light wave, box = 0
gal = wave.subs(xG=xG - v * tG)                  # Galilean-boosted
GG = 1 / sqrt(1 - v ** 2 / c ** 2)
lor = wave.subs({xG: GG * (xG - v * tG), tG: GG * (tG - v * xG / c ** 2)}, )
ok("light wave: Lorentz-boosted still solves box = 0; Galilean-boosted gives box = (2v/c + v^2/c^2) k^2 f != 0",
   zero(box(wave, tG, xG)) and zero(box(lor, tG, xG) / lor)
   and zero(box(gal, tG, xG) / gal - (2 * v / c + v ** 2 / c ** 2) * kk ** 2))
xs = function('xs')(tG)
ok("Newton m x'' = F is Galilean covariant: x -> x - v t leaves the acceleration unchanged",
   zero(diff(xs - v * tG, tG, 2) - diff(xs, tG, 2)))

print("\nAll checks passed.")
