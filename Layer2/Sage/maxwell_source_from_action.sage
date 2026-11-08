#!/usr/bin/env sage
# maxwell_source_from_action - the source equations and the 4 pi from the action
# Supplementary Materials (SR-EM): step [E3], Sec. S3 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eq (67) (Weyl's
#   variational principle, with the F_jk F^jk term), Eqs (69)-(70) (source
#   equations dF_jk/dx_k = (4 pi/c) J_j, Gaussian units), Eq (72). Book (Williams
#   2011) Eqs 11.5-11.8. Report p.50: Weyl's interpretation of phi_j.
#
# Claim checked (E3 of the SR-EM project):
#   A. In the Report's convention (x0 = ict, x4 = gamma/a0, Euclidean index sums),
#      the Lagrangian density
#          L = -(1/16 pi) F_jk F_jk + (1/c) J_j A_j ,   F = dA,
#      has Euler-Lagrange equations EXACTLY dF_jk/dx_k = (4 pi/c) J_j, all five
#      components: the Report's Eq 70 with its coefficient. In physical fields
#      L = (E^2 - B^2)/8 pi + (V0^2 - V^2)/8 pi - rho Phi + J.A/c + J4 A4/c,
#      the standard Gaussian Maxwell Lagrangian plus the V-sector.
#   B. The interaction term has the SAME sign and normalisation as the particle
#      coupling (q/c) A_j u_j of E1 (summed over charges, J = rho dx/dt), so the
#      field equations and the force law come from ONE action. Gauge invariance
#      of the action (A -> A + d Lambda, up to a boundary term) holds iff
#      d_j J_j = 0: Report Eq 72 is the Noether condition of the gauge symmetry.
#   C. Reduction (d/dgamma = 0, as in E2): the 5D density is the 4D Maxwell
#      density plus a decoupled massless scalar A4 (per unit x4; the x4 extent
#      multiplies field and interaction terms alike). Varying it gives Gauss and
#      Ampere-Maxwell with 4 pi.
#   D. The coefficient is physical: with E1's force qE, Gauss's law with 4 pi
#      gives Coulomb's law F = q q'/r^2 (Gaussian units, unit coefficient), like
#      charges repel. CONTROLS: coefficient -1/8 pi gives 2 pi (Coulomb off by 2);
#      the opposite overall sign of the F^2 term gives div E = -4 pi rho, so like
#      charges attract (excluded).
#
# Inputs:
#   ANSATZ: the field Lagrangian is the F^2 (Maxwell) term of Weyl's action
#     (Report Eq 67), adopted, not derived from the three laws -- just as
#     Maxwell's theory postulates its action or its source equations.
#   IDENTIFICATION: A_j = EM potential (as in E1); Gaussian units (the Report's).
# NOT here: why the F^2 term (Weyl's procedure, GR-SM ledger G1/einstein_from_dt_action).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


c, a0 = var('c a0', domain='positive')
t, y1, y2, y3, gm = var('t y1 y2 y3 gm', domain='real')
args = (t, y1, y2, y3, gm)
sp = [y1, y2, y3]


def d(f, j):
    if j == 0:
        return -I / c * diff(f, t)
    if j == 4:
        return a0 * diff(f, gm)
    return diff(f, sp[j - 1])


grad = lambda f: [diff(f, s) for s in sp]
div = lambda v: sum(diff(v[a], sp[a]) for a in range(3))
curl = lambda v: [diff(v[2], y2) - diff(v[1], y3), diff(v[0], y3) - diff(v[2], y1),
                  diff(v[1], y1) - diff(v[0], y2)]

print("=" * 70)
print("maxwell_source_from_action.sage")
print("=" * 70)

# jet variables: Asym[j] ~ A_j, Dsym[j][k] ~ dA_j/dx_k, Jsym[j] ~ J_j
Asym = [var('A_%d' % j) for j in range(5)]
Dsym = [[var('D_%d%d' % (j, k)) for k in range(5)] for j in range(5)]
Jsym = [var('J_%d' % j) for j in range(5)]


def lagr(kF, kJ):
    Fs = [[Dsym[k][j] - Dsym[j][k] for k in range(5)] for j in range(5)]   # F_jk = d_j A_k - d_k A_j
    return kF * sum(Fs[j][k] ** 2 for j in range(5) for k in range(5)) + \
        kJ * sum(Jsym[j] * Asym[j] for j in range(5))


# actual fields
Phi = function('Phi')(*args)
Av = [function('Q%d' % a)(*args) for a in (1, 2, 3)]
A4 = function('A4')(*args)
A = [I * Phi] + Av + [A4]
rho = function('rho')(*args)
Jv = [function('J%d' % a)(*args) for a in (1, 2, 3)]
J4 = function('J4')(*args)
J = [I * c * rho] + Jv + [J4]
F = matrix(SR, 5, 5, lambda j, k: d(A[k], j) - d(A[j], k))
sub = {}
for j in range(5):
    sub[Asym[j]] = A[j]
    sub[Jsym[j]] = J[j]
    for k in range(5):
        sub[Dsym[j][k]] = d(A[j], k)


def euler_lagrange(Ls):
    out = []
    for j in range(5):
        e = diff(Ls, Asym[j]).subs(sub)
        e -= sum(d(diff(Ls, Dsym[j][k]).subs(sub), k) for k in range(5))
        out.append(e)
    return out


print("\n(A) Euler-Lagrange of L = -(1/16 pi) F_jk F_jk + (1/c) J_j A_j")
L0 = lagr(-1 / (16 * pi), 1 / c)
EL = euler_lagrange(L0)
srcs = [sum(d(F[j, k], k) for k in range(5)) - 4 * pi / c * J[j] for j in range(5)]
ok("EL_j = -(1/4 pi) [dF_jk/dx_k - (4 pi/c) J_j] for all five j: Report Eq 70 with 4 pi",
   all(zero(EL[j] + srcs[j] / (4 * pi)) for j in range(5)))
E = [-I * F[0, a + 1] for a in range(3)]
B = [F[2, 3], -F[1, 3], F[1, 2]]
V0 = -I * F[0, 4]
V = [F[a + 1, 4] for a in range(3)]
Lphys = L0.subs(sub)
sq = lambda v: sum(x ** 2 for x in v)
ok("L = (E^2 - B^2)/8pi + (V0^2 - V^2)/8pi - rho Phi + J.A/c + J4 A4/c (standard Gaussian form + V-sector)",
   zero(Lphys - ((sq(E) - sq(B)) / (8 * pi) + (V0 ** 2 - sq(V)) / (8 * pi)
                 - rho * Phi + sum(Jv[a] * Av[a] for a in range(3)) / c + J4 * A4 / c)))
srcE2 = {
    'Gauss': div(E) + a0 * diff(V0, gm) - 4 * pi * rho,
    'Ampere': [curl(B)[a] - diff(E[a], t) / c + a0 * diff(V[a], gm) - 4 * pi / c * Jv[a] for a in range(3)],
    'h': div(V) + diff(V0, t) / c + 4 * pi / c * J4,
}
ok("the five EL equations are E2's [d], [c], [h] (same fields, same signs)",
   zero(EL[0] + I * srcE2['Gauss'] / (4 * pi))
   and all(zero(EL[a + 1] + srcE2['Ampere'][a] / (4 * pi)) for a in range(3))
   and zero(EL[4] - srcE2['h'] / (4 * pi)))

print("\n(B) One action for fields and particles; gauge invariance <=> Eq 72")
m, q = var('m q', domain='positive')
U = list(var('w0 w1 w2 w3 w4'))
x = list(var('z0 z1 z2 z3 z4'))
Ap = [function('P%d' % j)(*x) for j in range(5)]
Lpart_int = q / c * sum(Ap[j] * U[j] for j in range(5))
ok("particle coupling (q/c) A_j u_j (E1) and field coupling (1/c) J_j A_j: same sign, J = sum q u",
   zero(Lpart_int - (1 / c) * sum((q * U[j]) * Ap[j] for j in range(5))))
Lam = function('Lam')(*args)
Ag = [A[j] + d(Lam, j) for j in range(5)]
subg = dict(sub)
for j in range(5):
    subg[Asym[j]] = Ag[j]
    for k in range(5):
        subg[Dsym[j][k]] = d(Ag[j], k)
dL = L0.subs(subg) - L0.subs(sub)
bdry = sum(d(J[j] * Lam, j) for j in range(5)) / c
noether = -Lam * sum(d(J[j], j) for j in range(5)) / c
ok("delta L = (1/c) d_j(J_j Lambda) - (Lambda/c) d_j J_j: F^2 term exactly invariant",
   zero(dL - bdry - noether))
ok("so the action is gauge invariant (up to a boundary term) iff d_j J_j = 0 = Report Eq 72",
   zero(sum(d(J[j], j) for j in range(5)) - (diff(rho, t) + div(Jv) + a0 * diff(J4, gm))))

print("\n(C) Reduction d/dgamma = 0: 4D Maxwell density + a decoupled scalar")
ph = function('ph')(t, *sp)
Qr = [function('q%d' % a)(t, *sp) for a in (1, 2, 3)]
a4 = function('a4')(t, *sp)
rr = function('r')(t, *sp)
jr = [function('j%d' % a)(t, *sp) for a in (1, 2, 3)]
j4 = function('j4')(t, *sp)
Ar = [I * ph] + Qr + [a4]
Jr = [I * c * rr] + jr + [j4]
subr = {}
for j in range(5):
    subr[Asym[j]] = Ar[j]
    subr[Jsym[j]] = Jr[j]
    for k in range(5):
        subr[Dsym[j][k]] = d(Ar[j], k)
Er = [-grad(ph)[a] - diff(Qr[a], t) / c for a in range(3)]
Br = curl(Qr)
L4 = (sq(Er) - sq(Br)) / (8 * pi) - rr * ph + sum(jr[a] * Qr[a] for a in range(3)) / c
Ls = (diff(a4, t) ** 2 / c ** 2 - sq(grad(a4))) / (8 * pi) + j4 * a4 / c
ok("L(d/dgamma = 0) = L_Maxwell,4D(Phi, A) + L_scalar(A4): no cross terms",
   zero(L0.subs(subr) - L4 - Ls))
# vary the 4D Maxwell density directly (standard 4D field EL in t, x)
phs, Qs = var('PH'), [var('QQ%d' % a) for a in (1, 2, 3)]
dph = [var('dPH_%d' % k) for k in range(4)]            # d/dt, d/dy1..3
dQ = [[var('dQ%d_%d' % (a, k)) for k in range(4)] for a in range(3)]
Es = [-dph[a + 1] - dQ[a][0] / c for a in range(3)]
Bs = [dQ[2][2] - dQ[1][3], dQ[0][3] - dQ[2][1], dQ[1][1] - dQ[0][2]]
L4s = (sq(Es) - sq(Bs)) / (8 * pi) - rr * phs + sum(jr[a] * Qs[a] for a in range(3)) / c
crd4 = [t] + sp
s4 = {phs: ph}
for k in range(4):
    s4[dph[k]] = diff(ph, crd4[k])
for a in range(3):
    s4[Qs[a]] = Qr[a]
    for k in range(4):
        s4[dQ[a][k]] = diff(Qr[a], crd4[k])
ELph = diff(L4s, phs).subs(s4) - sum(diff(diff(L4s, dph[k]).subs(s4), crd4[k]) for k in range(4))
ELQ = [diff(L4s, Qs[a]).subs(s4) - sum(diff(diff(L4s, dQ[a][k]).subs(s4), crd4[k]) for k in range(4))
       for a in range(3)]
ok("vary Phi: div E = 4 pi rho (Gauss, Gaussian units)", zero(ELph - (div(Er) / (4 * pi) - rr)))
ok("vary A: curl B - (1/c) dE/dt = (4 pi/c) J (Ampere-Maxwell)",
   all(zero(ELQ[a] + (curl(Br)[a] - diff(Er[a], t) / c - 4 * pi / c * jr[a]) / (4 * pi)) for a in range(3)))

print("\n(D) The coefficient is physical: Coulomb's law; CONTROLS")
r, qq, q2 = var('r qq q2', domain='positive')
Phic = qq / r
Er_rad = -diff(Phic, r)
ok("Phi = q/r: E = q/r^2 and flux 4 pi r^2 E = 4 pi q (Gauss with 4 pi, point charge)",
   zero(Er_rad - qq / r ** 2) and zero(4 * pi * r ** 2 * Er_rad - 4 * pi * qq))
ok("force on q' (E1: F = q' E) = q q'/r^2, outward for like signs: Coulomb, unit coefficient",
   zero(q2 * Er_rad - qq * q2 / r ** 2) and bool(q2 * Er_rad > 0))
EL2 = euler_lagrange(lagr(-1 / (8 * pi), 1 / c))
ok("CONTROL: -1/8pi instead of -1/16pi gives dF = (2 pi/c) J (Coulomb off by a factor 2)",
   all(zero(EL2[j] + (sum(d(F[j, k], k) for k in range(5)) - 2 * pi / c * J[j]) / (2 * pi)) for j in range(5)))
ELw = euler_lagrange(lagr(+1 / (16 * pi), 1 / c))
ok("CONTROL: +1/16pi gives dF = -(4 pi/c) J: div E = -4 pi rho, like charges ATTRACT (excluded)",
   all(zero(ELw[j] - (sum(d(F[j, k], k) for k in range(5)) + 4 * pi / c * J[j]) / (4 * pi)) for j in range(5)))

print("\nAll checks passed.")
