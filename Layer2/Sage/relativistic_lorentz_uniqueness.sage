#!/usr/bin/env sage
# relativistic_lorentz_uniqueness - the Lorentz force is the ONLY variational
# Supplementary Materials (SR-EM): step [E5], Sec. S3 (code index: Sec. S8).
#   velocity-dependent force for DT's relativistic kinetic term
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980):
#   pp.54-60 (Sec. II.E, Eqs 45-51): Hamilton's principle with the work term of
#     the first law; the integrating factor phi gives the kinetic Lagrangian
#     mc^2 (1 - phi), phi = sqrt(1 - v^2/c^2) (derived in Book Eqs 5.110-5.120,
#     checked in velocity_factor_form.sage and relativistic_mechanics.sage, S2).
#   p.50 and p.97: the first law's work term and the force density K.
#
# Claim checked (E5 of the SR-EM project; closes the limit stated for E1, whose
# part C proved uniqueness only for a Newtonian kinetic term):
#   A. DT's kinetic Lagrangian L0 = -mc^2 phi has the velocity Hessian
#      H0 = m gam (1 + gam^2 v v^T / c^2), det H0 = m^3 gam^5 > 0 (nondegenerate),
#      so H0 is the acceleration multiplier of DT's free equation dp/dt = 0.
#   B. Variational converse, any velocity dependence: if the equation of motion
#      dp/dt = f(t, x, v), p = dL0/dv, comes from Hamilton's principle with a
#      Lagrangian L = L0 + L1 (the kinetic term of S2 kept, the multiplier H0),
#      then the acceleration terms force Hess_v(L1) = 0, so L1 is AFFINE in v:
#      L1 = -q Phi + (q/c) A.v. The force is then exactly q(E + v x B/c), with
#      E = -grad Phi - (1/c) dA/dt and B = curl A, so div B = 0 and Faraday
#      hold identically. The one-form premise of E1 (P1) is thereby DERIVED
#      from the kinetic term, not assumed. The argument does not use the form of
#      L0, so it holds for the Newtonian and relativistic kinetic terms alike.
#   C. Covariant form: a 4-force affine in the 4-velocity, f = M u + b, that
#      keeps the rest mass (u.f = 0 on the whole hyperboloid u.u = c^2) must
#      have b = 0 and eta M antisymmetric: f^mu = (q/c) F^mu_nu u^nu. The
#      solution space has dimension 6 (= the components of F).
#   D. CONTROLS (the premises are load-bearing):
#      D1 Nordstrom's scalar force (L = -mc^2 e^psi phi) keeps the rest mass and
#         is variational, but with multiplier e^psi H0, not H0; written over
#         H0 its force is NOT affine in v. The kinetic-term premise excludes it.
#      D2 a relativistic drag f = -k gam v (symmetric velocity coupling) admits
#         no affine L1: it is not variational with multiplier H0.
#      D3 a 4-force affine in u with a symmetric part (M = eta) violates
#         u.f = 0: it changes the rest mass.
#
# Premises (named, not derived here):
#   P2r the equation of motion comes from Hamilton's principle with DT's
#       kinetic Lagrangian -mc^2 phi (S2) and multiplier H0; the work term adds
#       no acceleration dependence to the kinetic part. [context; Report p.54]
#   (Part C) the 4-force is affine in u (the covariant form of B's result).
# What is NOT here: the source equations (E3) and the identification of A with
# the Weyl gauge vector (E1, I1-I2).

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


m, q, c = var('m q c', domain='positive')
t = var('t', domain='real')
X = list(var('x1 x2 x3', domain='real'))
Vv = list(var('v1 v2 v3', domain='real'))
Ac = list(var('a1 a2 a3', domain='real'))
idx = range(3)
vsq = sum(v ** 2 for v in Vv)
gam = 1 / sqrt(1 - vsq / c ** 2)


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def Dtot(G):
    """total time derivative along a path: d/dt G(t, x, v)"""
    return diff(G, t) + sum(diff(G, X[k]) * Vv[k] for k in idx) + \
        sum(diff(G, Vv[k]) * Ac[k] for k in idx)


def EL(L):
    """Euler-Lagrange expressions d/dt dL/dv_i - dL/dx_i"""
    return [Dtot(diff(L, Vv[i])) - diff(L, X[i]) for i in idx]


print("=" * 70)
print("relativistic_lorentz_uniqueness.sage")
print("=" * 70)

# ---------------------------------------------------------------------------
print("\n(A) DT's kinetic Lagrangian L0 = -m c^2 phi, phi = sqrt(1 - v^2/c^2) (S2)")
L0 = -m * c ** 2 * sqrt(1 - vsq / c ** 2)
H0 = matrix(SR, 3, 3, lambda i, j: diff(L0, Vv[i], Vv[j]))
H0_exp = matrix(SR, 3, 3, lambda i, j: m * gam * ((1 if i == j else 0) + gam ** 2 * Vv[i] * Vv[j] / c ** 2))
ok("Hess_v L0 = m gam (1 + gam^2 v v^T/c^2)", all(zero(H0[i, j] - H0_exp[i, j]) for i in idx for j in idx))
ok("det Hess_v L0 = m^3 gam^5 (> 0: nondegenerate, a valid multiplier)",
   zero(H0.det() - m ** 3 * gam ** 5))
p = [diff(L0, Vv[i]) for i in idx]
ok("p = dL0/dv = m gam v (relativistic momentum)", all(zero(p[i] - m * gam * Vv[i]) for i in idx))
EL0 = EL(L0)
ok("EL(L0)_i = (H0 a)_i = dp_i/dt (acceleration enters only through H0)",
   all(zero(EL0[i] - sum(H0[i, j] * Ac[j] for j in idx)) for i in idx))

# ---------------------------------------------------------------------------
print("\n(B) Converse: dp/dt = f(t,x,v) from L = L0 + L1 forces L1 affine in v")
L1g = function('L1')(t, *X, *Vv)
ELg = EL(L0 + L1g)
ok("acceleration coefficient of EL(L0 + L1) is H0 + Hess_v(L1), for generic L1",
   all(zero(diff(ELg[i], Ac[j]) - H0[i, j] - diff(L1g, Vv[i], Vv[j])) for i in idx for j in idx))
print("  -> dp/dt = f(t,x,v) has acceleration coefficient H0, so Hess_v(L1) = 0 at every (t,x,v)")

# Hess_v(L1) = 0 pointwise in (t, x): L1 to cubic order in v, coefficients free
mons = [(i,) for i in idx] + [(i, j) for i in idx for j in idx if i <= j] + \
       [(i, j, k) for i in idx for j in idx for k in idx if i <= j <= k]
coef = {mo: var('k_' + ''.join(str(s) for s in mo)) for mo in mons}
k0 = var('k_0')
L1p = k0 + sum(coef[mo] * prod(Vv[s] for s in mo) for mo in mons)
hes = [diff(L1p, Vv[i], Vv[j]).expand() for i in idx for j in idx]
eqs = []
for h in hes:
    # h is a polynomial in v of degree <= 1: constant part and slopes
    zero_v = {v: 0 for v in Vv}
    eqs += [h.subs(zero_v) == 0] + [diff(h, v) == 0 for v in Vv]
quad_cubic = [coef[mo] for mo in mons if len(mo) >= 2]
sol = solve(eqs, quad_cubic, solution_dict=True)
ok("Hess_v(L1) = 0 has a solution", len(sol) >= 1)
ok("Hess_v(L1) = 0 forces every quadratic and cubic coefficient to 0 (L1 affine in v)",
   all(zero(sol[0][k]) for k in quad_cubic))
ok("the linear coefficients stay free (L1 = alpha + beta.v survives)",
   all(coef[(i,)] not in sol[0] or not zero(sol[0][coef[(i,)]]) for i in idx))

# with L1 = -q Phi + (q/c) A.v: the force is the Lorentz force
Phi = function('Phi')(t, *X)
Av = [function('A%d' % (a + 1))(t, *X) for a in idx]
L1 = -q * Phi + q / c * sum(Av[a] * Vv[a] for a in idx)
E = [-diff(Phi, X[a]) - diff(Av[a], t) / c for a in idx]
B = [diff(Av[2], X[1]) - diff(Av[1], X[2]),
     diff(Av[0], X[2]) - diff(Av[2], X[0]),
     diff(Av[1], X[0]) - diff(Av[0], X[1])]
vxB = cross(Vv, B)
ELf = EL(L0 + L1)
ok("EL(L0 + L1) = 0 is dp/dt = q (E + v x B / c), relativistic p = m gam v",
   all(zero(ELf[i] - (sum(H0[i, j] * Ac[j] for j in idx) - q * (E[i] + vxB[i] / c))) for i in idx))
ok("power: v.f = q E.v (the magnetic part does no work)",
   zero(sum(Vv[i] * q * (E[i] + vxB[i] / c) for i in idx) - q * sum(E[i] * Vv[i] for i in idx)))
ok("energy: d(m gam c^2)/dt = v.dp/dt along the motion (H0 a . v = d(gam m c^2)/dt)",
   zero(Dtot(m * gam * c ** 2) - sum(Vv[i] * sum(H0[i, j] * Ac[j] for j in idx) for i in idx)))
divB = sum(diff(B[a], X[a]) for a in idx)
far = [diff(E[2], X[1]) - diff(E[1], X[2]) + diff(B[0], t) / c,
       diff(E[0], X[2]) - diff(E[2], X[0]) + diff(B[1], t) / c,
       diff(E[1], X[0]) - diff(E[0], X[1]) + diff(B[2], t) / c]
ok("the fields of a variational force obey div B = 0 and curl E + (1/c) dB/dt = 0 identically",
   zero(divB) and all(zero(e) for e in far))
Lam = function('Lam')(t, *X)
L1gauge = L1 + q / c * Dtot(Lam).subs({a: 0 for a in Ac})
ELgauge = EL(L0 + L1gauge)
ok("gauge: L1 + (q/c) dLambda/dt gives the same equations (Phi, A -> Phi - dLam/c dt, A + grad Lam)",
   all(zero(ELgauge[i] - ELf[i]) for i in idx))

# ---------------------------------------------------------------------------
print("\n(C) Covariant: affine 4-force keeping the rest mass is (q/c) F u, F antisymmetric")
eta = diagonal_matrix(QQ, [1, -1, -1, -1])
Mv = matrix(SR, 4, 4, lambda i, j: var('M%d%d' % (i, j)))
bv = vector(SR, [var('b%d' % i) for i in range(4)])
w = list(var('w1 w2 w3', domain='real'))
wsq = sum(x ** 2 for x in w)
# rational parametrisation of the whole future hyperboloid u.u = c^2 (|w| < 1)
u = vector(SR, [c * (1 + wsq) / (1 - wsq)] + [2 * c * w[a] / (1 - wsq) for a in idx])
ok("parametrisation lies on the hyperboloid: u.eta.u = c^2", zero(u * eta * u - c ** 2))
f = Mv * u + bv
expr = ((u * eta * f) * (1 - wsq) ** 2).expand()
# collect the coefficients of the polynomial in w by repeated differentiation at w = 0
lin = []
for e1 in range(5):
    for e2 in range(5 - e1):
        for e3 in range(5 - e1 - e2):
            cf = diff(expr, w[0], e1, w[1], e2, w[2], e3) if (e1 + e2 + e3) > 0 else expr
            cf = cf.subs({w[0]: 0, w[1]: 0, w[2]: 0})
            if not zero(cf):
                lin.append(cf == 0)
unk = list(Mv.list()) + list(bv)
solC = solve(lin, unk, solution_dict=True)
ok("u.f = 0 on the hyperboloid has a solution", len(solC) >= 1)
sC = solC[0]
Msol = Mv.subs(sC)
bsol = bv.subs(sC)
ok("b = 0", all(zero(x) for x in bsol))
etaM = eta * Msol
ok("eta M is antisymmetric: f_mu = (q/c) F_mu_nu u^nu with F antisymmetric",
   all(zero(etaM[i, j] + etaM[j, i]) for i in range(4) for j in range(4)))
# the constraints are linear in (M, b): dimension = 20 - rank of their coefficient matrix
Cmat = matrix(SR, [[diff(eq.lhs(), x) for x in unk] for eq in lin])
Cmat = Cmat.subs({c: 1}).change_ring(QQ)
ok("the solution space has dimension 20 - rank = 6 (the components of F)",
   len(unk) - Cmat.rank() == 6)

# ---------------------------------------------------------------------------
print("\n(D) CONTROLS")
psi = function('psi')(*X)
LN = -m * c ** 2 * exp(psi) * sqrt(1 - vsq / c ** 2)
HN = matrix(SR, 3, 3, lambda i, j: diff(LN, Vv[i], Vv[j]))
ok("D1 Nordstrom L = -mc^2 e^psi phi: multiplier e^psi H0 (not H0)",
   all(zero(HN[i, j] - exp(psi) * H0[i, j]) for i in idx for j in idx))
ELN = EL(LN)
# over the DT multiplier H0, the equation reads H0 a = fN with fN = -e^-psi (EL_N - e^psi H0 a)
fN = [(-(ELN[i] - exp(psi) * sum(H0[i, j] * Ac[j] for j in idx)) * exp(-psi)) for i in idx]
ok("D1 its force has no acceleration terms (a genuine force law f(x, v))",
   all(zero(diff(fN[i], Ac[j])) for i in idx for j in idx))
ok("D1 written over H0, its force is NOT affine in v (second v-derivative nonzero): excluded by P2r",
   not zero(diff(fN[0], Vv[0], Vv[0])))
kd = var('kd', domain='positive')
fD = [-kd * gam * Vv[i] for i in idx]
# an affine L1 gives f_i = qE_i + (v x B)_i: its v-Jacobian is antisymmetric; drag's is not
JD = matrix(SR, 3, 3, lambda i, j: diff(fD[i], Vv[j]))
ok("D2 relativistic drag: v-Jacobian not antisymmetric (no affine L1, not variational over H0)",
   not zero(JD[0, 0]))
uS = vector(SR, [c * gam] + [gam * Vv[a] for a in idx])
fS = uS                      # M = identity: eta M = eta, symmetric
ok("D3 symmetric affine 4-force f^mu = u^mu: u.eta.f = c^2 != 0 (rest mass not kept)",
   zero(uS * eta * fS - c ** 2) and not zero(uS * eta * fS))

print("\nAll checks passed.")
