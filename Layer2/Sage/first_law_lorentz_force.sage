#!/usr/bin/env sage
# first_law_lorentz_force - the first law's work term gives the Lorentz force
# Supplementary Materials (SR-EM): step [E1], Sec. S3 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980):
#   p.50 (Sec. II.D.2): "the work terms are path dependent and the nonvanishing
#     of the curl components of phi_i is equivalent to the statement that the
#     potential function phi is path dependent ... we shall not show the
#     connection here ... if we adopt Weyl's interpretation";
#   pp.54-55 (Sec. II.E): Hamilton's principle with the work term of the first
#     law, dE = dU - F dq;
#   Eqs (65)-(66): potential five-vector phi_j and field tensor F = d(phi);
#   p.97: force density K = Div T, and "with the interpretation that the force
#     density components ... are the force density vectors which appear in the
#     first law as F, ... the existence of the vector field phi_j is also
#     demanded". This script supplies the connection p.50 defers.
#   Book (Williams 2011) Eqs 11.55-11.59 give the same K.
#
# Claim checked (E1 of the SR-EM project):
#   A. A work term that is a path-dependent potential, i.e. the line integral of
#      a one-form A_j dx^j along the world line (linear in the displacements, as
#      the first law's F.dx is), adds to the equations of motion EXACTLY the
#      force (q/c) F_jk u^k with F = dA, and nothing else. In 3+1 form this is
#      q(E + v x B/c), with power qE.v; it preserves u.u (rest mass).
#   B. The force vanishes iff the potential is path-independent: the loop
#      integral of A equals the flux of F (Stokes). CONTROL: an exact one-form
#      (A = d Lambda) gives no force and leaves the equations of motion
#      unchanged (gauge invariance; this is the integrable, real-phi sector).
#   C. Converse (Helmholtz conditions, Newtonian kinetic term): a velocity-
#      dependent force that comes from ANY Lagrangian must be affine in v with
#      an antisymmetric coefficient, F = E + v x B, and its coefficients must
#      satisfy div B = 0 and curl E + dB/dt = 0. So the Lorentz form is the
#      ONLY variational velocity-dependent force; it is not chosen.
#   D. In 5D, in the Report's own convention (x0 = ict, x4 = gamma/a0), the
#      particle-side force density from the one-form term, summed over charges
#      (J = rho dx/dt), EQUALS the field-side K = Div T of Report p.97
#      component by component. Williams' "interpretation" (first-law F = K) is
#      therefore an identity, not an extra step. With u4 = 0 and the potential
#      independent of x4 with A_4 = 0 it reduces to the 4D Lorentz force density.
#
# Premises (named, not derived here):
#   P1 the path-dependent potential of the first law is a one-form on the
#      manifold, i.e. linear in dx^j with position-dependent coefficients (the
#      Pfaffian structure of the first law). [context]
#   P2 (part C only) Newtonian kinetic term, multiplier = identity. The
#      relativistic sufficiency is part A; relativistic necessity is not checked.
# Identifications (not derived; input category "identification"):
#   I1 the one-form A_j is the Weyl gauge vector phi_j of Eqs (65)-(66), with the
#      imaginary (phase) coupling of the charge sector, phi_j = i(q/hbar c) A_j.
#   I2 A_j is the electromagnetic potential and q the charge (naming plus units).
# What is NOT here: the source equations dF = J (E3), the explicit 7 -> 4
# reduction (E2), and the identity of c with the stability-metric c (E4).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


m, q, c = var('m q c', domain='positive')

print("=" * 70)
print("first_law_lorentz_force.sage")
print("=" * 70)

# ---------------------------------------------------------------------------
print("\n(A) 4D, metric (+,-,-,-): Euler-Lagrange of L = (m/2) g(u,u) + (q/c) A_j u^j")
X = list(var('x0 x1 x2 x3', domain='real'))
V = list(var('v0 v1 v2 v3', domain='real'))
Acc = list(var('w0 w1 w2 w3', domain='real'))
g = diagonal_matrix(SR, [1, -1, -1, -1])
A = [function('A%d' % j)(*X) for j in range(4)]     # covariant components


def Dtot(G, xs, vs, accs):
    """total derivative along the path: d/ds G(x, v)"""
    return sum(diff(G, xs[k]) * vs[k] for k in range(len(xs))) + \
        sum(diff(G, vs[k]) * accs[k] for k in range(len(xs)))


L = QQ(1) / 2 * m * sum(g[j, j] * V[j] ** 2 for j in range(4)) + \
    q / c * sum(A[j] * V[j] for j in range(4))
F4 = matrix(SR, 4, 4, lambda j, k: diff(A[k], X[j]) - diff(A[j], X[k]))
EL = [Dtot(diff(L, V[j]), X, V, Acc) - diff(L, X[j]) for j in range(4)]
ok("EL_j = m g_jj a^j - (q/c) F_jk u^k, F = dA, for generic A (one-form term adds only this)",
   all(zero(EL[j] - (m * g[j, j] * Acc[j] - q / c * sum(F4[j, k] * V[k] for k in range(4))))
       for j in range(4)))
ok("F_jk u^j u^k = 0: the force preserves g(u,u) (rest mass constant)",
   zero(sum(F4[j, k] * V[j] * V[k] for j in range(4) for k in range(4))))

# 3+1 split: x0 = c t, A_j = (Phi, -Avec), u = gam (c, w)
t = var('t', domain='real')
xs3 = list(var('y1 y2 y3', domain='real'))
Phi = function('Phi')(t, *xs3)
Av = [function('Av%d' % a)(t, *xs3) for a in range(1, 4)]
gam = var('gam', domain='positive')
wv = list(var('u1 u2 u3', domain='real'))
Alow = [Phi] + [-Av[a] for a in range(3)]
crd = [None] + xs3


def d4(f, j):           # d/dx^j with x0 = c t
    return diff(f, t) / c if j == 0 else diff(f, crd[j])


F31 = matrix(SR, 4, 4, lambda j, k: d4(Alow[k], j) - d4(Alow[j], k))
Uup = [gam * c] + [gam * wv[a] for a in range(3)]
E = [-diff(Phi, xs3[a]) - diff(Av[a], t) / c for a in range(3)]
B = [diff(Av[2], xs3[1]) - diff(Av[1], xs3[2]),
     diff(Av[0], xs3[2]) - diff(Av[2], xs3[0]),
     diff(Av[1], xs3[0]) - diff(Av[0], xs3[1])]
cross = lambda a, b: [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
wxB = cross(wv, B)
# raised force f^i = g^{ii} (q/c) F_ik u^k
fup = [g[i, i] * q / c * sum(F31[i, k] * Uup[k] for k in range(4)) for i in range(4)]
ok("spatial force = gam q (E + w x B / c), E = -grad Phi - dA/c dt, B = curl A",
   all(zero(fup[a + 1] - gam * q * (E[a] + wxB[a] / c)) for a in range(3)))
ok("time component = gam q (E.w)/c: power q E.w, the work rate of the first law",
   zero(fup[0] - gam * q * sum(E[a] * wv[a] for a in range(3)) / c))
ok("magnetic part does no work: w.(w x B) = 0",
   zero(sum(wv[a] * wxB[a] for a in range(3))))

# ---------------------------------------------------------------------------
print("\n(B) Path dependence <=> F != 0; exact one-form = no force (CONTROL)")
h1, h2 = var('h1 h2', domain='positive')
cs = [var("k%d" % i) for i in range(20)]
mons = [1, x1, x2, x1 ** 2, x1 * x2, x2 ** 2, x1 ** 3, x1 ** 2 * x2, x1 * x2 ** 2, x2 ** 3]
P1 = sum(cs[i] * mons[i] for i in range(10))
P2 = sum(cs[10 + i] * mons[i] for i in range(10))
s_ = var('s_', domain='real')
loop = (integrate(P1.subs(x1=s_, x2=0), s_, 0, h1)
        + integrate(P2.subs(x1=h1, x2=s_), s_, 0, h2)
        - integrate(P1.subs(x1=s_, x2=h2), s_, 0, h1)
        - integrate(P2.subs(x1=0, x2=s_), s_, 0, h2))
flux = integrate(integrate(diff(P2, x1) - diff(P1, x2), x1, 0, h1), x2, 0, h2)
ok("loop integral of A around a rectangle = flux of F_12 (cubic A, exact)", zero(loop - flux))
Lam = function('Lam')(*X)
Ag = [A[j] + diff(Lam, X[j]) for j in range(4)]
Lg = QQ(1) / 2 * m * sum(g[j, j] * V[j] ** 2 for j in range(4)) + \
    q / c * sum(Ag[j] * V[j] for j in range(4))
ELg = [Dtot(diff(Lg, V[j]), X, V, Acc) - diff(Lg, X[j]) for j in range(4)]
ok("CONTROL: A -> A + d(Lambda) leaves the equations of motion unchanged",
   all(zero(ELg[j] - EL[j]) for j in range(4)))
Fex = matrix(SR, 4, 4, lambda j, k: diff(diff(Lam, X[k]), X[j]) - diff(diff(Lam, X[j]), X[k]))
ok("CONTROL: exact one-form (A = d Lambda) has F = 0, so no force",
   all(zero(Fex[j, k]) for j in range(4) for k in range(4)))

# ---------------------------------------------------------------------------
print("\n(C) Converse: Helmholtz conditions for a'' = f(t, x, v), multiplier = identity")
vv = list(var('p1 p2 p3', domain='real'))
idx = range(3)
# (C1) H2 pointwise: df_i/dv_j + df_j/dv_i = 0 for all v, f at most quadratic
aa = [var('a_%d' % i) for i in idx]
bb = [[var('b_%d%d' % (i, j)) for j in idx] for i in idx]
cc = {}
for i in idx:
    for j in idx:
        for k in idx:
            if j <= k:
                cc[(i, j, k)] = var('c_%d%d%d' % (i, j, k))
fq = [aa[i] + sum(bb[i][j] * vv[j] for j in idx)
      + sum(cc[(i, j, k)] * vv[j] * vv[k] for j in idx for k in idx if j <= k) for i in idx]
eqs = []
for i in idx:
    for j in idx:
        h = (diff(fq[i], vv[j]) + diff(fq[j], vv[i])).expand()
        # h is affine in v (f is at most quadratic): constant part + each slope
        v0 = {vk: 0 for vk in vv}
        eqs += [h.subs(v0) == 0] + [diff(h, vk) == 0 for vk in vv]
unk = [bb[i][j] for i in idx for j in idx] + list(cc.values())
sol = solve(eqs, unk, solution_dict=True)
ok("H2 has a solution", len(sol) >= 1)
s0 = sol[0]
ok("H2 forces every quadratic coefficient c_ijk = 0 (force affine in v)",
   all(zero(s0[cc[key]]) for key in cc))
ok("H2 forces b_ij = -b_ji (antisymmetric: b_ij v_j = (v x B)_i)",
   all(zero(s0[bb[i][j]] + s0[bb[j][i]]) for i in idx for j in idx))

# (C2) H3 for f = E + v x B with generic E(t,x), B(t,x)
Eg = [function('E%d' % a)(t, *xs3) for a in range(1, 4)]
Bg = [function('B%d' % a)(t, *xs3) for a in range(1, 4)]
vB = cross(vv, Bg)
fl = [Eg[i] + vB[i] for i in idx]
M = [[diff(fl[i], vv[j]) for j in idx] for i in idx]
ok("M_ij = df_i/dv_j is v-independent and antisymmetric",
   all(zero(diff(M[i][j], vv[k])) for i in idx for j in idx for k in idx)
   and all(zero(M[i][j] + M[j][i]) for i in idx for j in idx))


def Dt(G):
    return diff(G, t) + sum(vv[k] * diff(G, xs3[k]) for k in idx) + \
        sum(fl[k] * diff(G, vv[k]) for k in idx)


# antisymmetric part of Phi_ij = -df_i/dx_j - (1/4)(M M)_ij + (1/2) Dt(M_ij); (M M) symmetric
H3 = {}
for (i, j) in [(1, 2), (2, 0), (0, 1)]:
    H3[(i, j)] = (-(diff(fl[i], xs3[j]) - diff(fl[j], xs3[i]))
                  + QQ(1) / 2 * Dt(M[i][j] - M[j][i])).expand()
faraday = [diff(Eg[2], xs3[1]) - diff(Eg[1], xs3[2]) + diff(Bg[0], t),
           diff(Eg[0], xs3[2]) - diff(Eg[2], xs3[0]) + diff(Bg[1], t),
           diff(Eg[1], xs3[0]) - diff(Eg[0], xs3[1]) + diff(Bg[2], t)]
divB = sum(diff(Bg[a], xs3[a]) for a in idx)
# H3_(ij) = (Faraday)_l + v_l div B  (l = the third index, cyclic)
lab = {(1, 2): 0, (2, 0): 1, (0, 1): 2}
ok("H3 = (curl E + dB/dt)_l + v_l div B for each l: H3 holds for all v iff Faraday AND div B = 0",
   all(zero(H3[key] - faraday[lab[key]] - vv[lab[key]] * divB) for key in H3))
# sufficiency check with potentials
Ep = [-diff(Phi, xs3[a]) - diff(Av[a], t) for a in idx]          # c = 1 units here
Bp = B
far_p = [diff(Ep[2], xs3[1]) - diff(Ep[1], xs3[2]) + diff(Bp[0], t),
         diff(Ep[0], xs3[2]) - diff(Ep[2], xs3[0]) + diff(Bp[1], t),
         diff(Ep[1], xs3[0]) - diff(Ep[0], xs3[1]) + diff(Bp[2], t)]
ok("with E, B from potentials (c=1), Faraday and div B = 0 hold identically",
   all(zero(e) for e in far_p) and zero(sum(diff(Bp[a], xs3[a]) for a in idx)))
fsym = [Eg[i] + sum(var('s%d%d' % (min(i, j), max(i, j))) * vv[j] for j in idx) for i in idx]
hs = (diff(fsym[0], vv[1]) + diff(fsym[1], vv[0]))
ok("CONTROL: a symmetric velocity coupling (s_01 != 0) violates H2", not zero(hs))

# ---------------------------------------------------------------------------
print("\n(D) 5D, Report convention (x0 = ict, x4 = gamma/a0): particle side = Div T side")
y = list(var('z0 z1 z2 z3 z4', domain='real'))
U5 = list(var('r0 r1 r2 r3 r4'))
W5 = list(var('q0 q1 q2 q3 q4'))
A5 = [function('P%d' % j)(*y) for j in range(5)]
L5 = QQ(1) / 2 * m * sum(U5[j] ** 2 for j in range(5)) + q / c * sum(A5[j] * U5[j] for j in range(5))
F5g = matrix(SR, 5, 5, lambda j, k: diff(A5[k], y[j]) - diff(A5[j], y[k]))
EL5 = [Dtot(diff(L5, U5[j]), y, U5, W5) - diff(L5, y[j]) for j in range(5)]
ok("5D EL_j = m a_j - (q/c) F_jk u^k (Report convention, Euclidean form)",
   all(zero(EL5[j] - (m * W5[j] - q / c * sum(F5g[j, k] * U5[k] for k in range(5)))) for j in range(5)))

# potentials in physical form: A_0 = i Phi, A_a = Avec_a, A_4 = A4; d/dx0 = -(i/c) d/dt
x4 = var('x4', domain='real')
Phi5 = function('Phi5')(t, *xs3, x4)
Av5 = [function('Q%d' % a)(t, *xs3, x4) for a in range(1, 4)]
A4f = function('A4f')(t, *xs3, x4)
A5p = [I * Phi5] + Av5 + [A4f]
crd5 = [None] + xs3 + [x4]


def d5(f, j):
    return -I / c * diff(f, t) if j == 0 else diff(f, crd5[j])


F5 = matrix(SR, 5, 5, lambda j, k: d5(A5p[k], j) - d5(A5p[j], k))
E5 = [-I * F5[0, a + 1] for a in range(3)]
B5 = [F5[2, 3], -F5[1, 3], F5[1, 2]]
Vf = [F5[a + 1, 4] for a in range(3)]
V0 = -I * F5[0, 4]
ok("E = -grad Phi - (1/c) dA/dt and B = curl A (standard, from F01 = iE etc.)",
   all(zero(E5[a] - (-diff(Phi5, xs3[a]) - diff(Av5[a], t) / c)) for a in range(3))
   and zero(B5[0] - (diff(Av5[2], xs3[1]) - diff(Av5[1], xs3[2])))
   and zero(B5[1] - (diff(Av5[0], xs3[2]) - diff(Av5[2], xs3[0])))
   and zero(B5[2] - (diff(Av5[1], xs3[0]) - diff(Av5[0], xs3[1]))))
ok("F has the Report's layout: F01=iE1, F12=B3, F13=-B2, F23=B1, F04=iV0, Fa4=Va",
   zero(F5[0, 1] - I * E5[0]) and zero(F5[1, 2] - B5[2]) and zero(F5[1, 3] + B5[1])
   and zero(F5[2, 3] - B5[0]) and zero(F5[0, 4] - I * V0))

rho = var('rho', domain='real')
uw = list(var('g1 g2 g3', domain='real'))
u4 = var('u4', domain='real')
dxdt = [I * c] + uw + [u4]                      # dx^k/dt, x0 = ict
J = [rho * e for e in dxdt]                     # J = (ic rho, rho w, rho u4): Report's J
Kpart = [sum(F5[j, k] * J[k] for k in range(5)) / c for j in range(5)]  # sum over charges: n q -> rho
Jv = [J[1], J[2], J[3]]
JxB = cross(Jv, B5)
K_report = [I / c * (sum(Jv[a] * E5[a] for a in range(3)) + J[4] * V0)] + \
    [rho * E5[a] + JxB[a] / c + J[4] * Vf[a] / c for a in range(3)] + \
    [rho * V0 - sum(Jv[a] * Vf[a] for a in range(3)) / c]
ok("particle-side force density (1/c) F_jk J^k = Report p.97 K = Div T, all 5 components",
   all(zero(Kpart[j] - K_report[j]) for j in range(5)))

red = {u4: 0}
Kred = [k.subs(red) for k in Kpart]
# 4D limit: potential independent of x4 and A_4 = 0 => V = 0
A5r = [I * function('Phr')(t, *xs3)] + [function('Qr%d' % a)(t, *xs3) for a in range(1, 4)] + [0]
F5r = matrix(SR, 5, 5, lambda j, k: d5(A5r[k], j) - d5(A5r[j], k))
ok("x4-independent potential with A_4 = 0 => V0 = V1 = V2 = V3 = 0",
   all(zero(F5r[j, 4]) for j in range(5)))
Er = [-I * F5r[0, a + 1] for a in range(3)]
Br = [F5r[2, 3], -F5r[1, 3], F5r[1, 2]]
Kr = [sum(F5r[j, k] * J[k] for k in range(5)) / c for j in range(5)]
Kr = [k.subs(red) for k in Kr]
wxBr = cross(uw, Br)
ok("u4 = 0 and V = 0: K_a = rho (E + w x B/c)_a (4D Lorentz force density), K_4 = 0",
   all(zero(Kr[a + 1] - rho * (Er[a] + wxBr[a] / c)) for a in range(3)) and zero(Kr[4]))
ok("u4 = 0 and V = 0: K_0 = (i/c) J.E, the first law's work rate",
   zero(Kr[0] - I / c * sum(rho * uw[a] * Er[a] for a in range(3))))
ok("CONTROL: with u4 = 0 but V != 0 the mass force K_4 = rho V0 - J.V/c survives",
   not zero(Kred[4]))

print("\nAll checks passed.")
