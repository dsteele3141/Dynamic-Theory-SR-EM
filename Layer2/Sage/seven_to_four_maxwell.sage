#!/usr/bin/env sage
# seven_to_four_maxwell - the seven 5D field equations reduce to Maxwell's four
# Supplementary Materials (SR-EM): step [E2], Sec. S3 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eqs (66), (68)-(70),
#   (72) and p.88: "Equations (68) and (70) form a set of seven Maxwell-type
#   equations which obviously reduce to Maxwell's four equations if the mass
#   density is held fixed." The reduction is stated, not shown; this script shows
#   it. The Report's digitised text of Eqs 68/70 is unreadable, so the printed
#   forms are compared with the Book (Williams 2011, Eqs 11.4-11.8), which also
#   carries the corrected Eq-68d sign found by Dan Ross.
#
# Claim checked (E2 of the SR-EM project):
#   A. Bianchi (dF = 0, 10 components) in the Report's convention (x0 = ict,
#      x4 = gamma/a0, so d/dx4 = a0 d/dgamma; F01 = iE1, F12 = B3, F04 = iV0,
#      Fa4 = Va) is EXACTLY four vector/scalar equations:
#        [a] div B = 0                       [b] curl E + (1/c) dB/dt = 0
#        [f] curl V + a0 dB/dgamma = 0       [g] grad V0 + (1/c) dV/dt = a0 dE/dgamma
#      and all ten vanish identically when F = dA.
#   B. The source equations dF_jk/dx_k = (4 pi/c) J_j, J = (i c rho, J, J4),
#      are EXACTLY three:
#        [c] curl B - (1/c) dE/dt + a0 dV/dgamma = (4 pi/c) J
#        [d] div E + a0 dV0/dgamma = 4 pi rho
#        [h] div V + (1/c) dV0/dt = -(4 pi/c) J4
#      and [e] dJ_j/dx_j = 0, i.e. drho/dt + div J + a0 dJ4/dgamma = 0
#      (Report Eq 72), follows identically from F antisymmetric.
#   C. Reduction. Under ONE condition, fields independent of the mass coordinate
#      (d/dgamma = 0: the Report's "mass density held fixed"):
#        [a], [b], [c], [d] are Maxwell's four equations EXACTLY, and V does not
#        enter them: the V-sector decouples. V = 0 is NOT needed for Maxwell.
#      Charge conservation needs in addition d(J4)/dgamma = 0; with u4 = 0
#      (conservation of mass) J4 = rho u4 = 0 and it is the classical equation,
#      which then also follows from [c], [d] alone.
#      The decoupled sector is a massless scalar: V0 = -(1/c) dA4/dt, V = grad A4,
#      and [h] is the wave equation for A4 at speed c with source J4 (zero when
#      u4 = 0). A gauge function independent of gamma cannot remove A4, so V = 0
#      is a separate condition (A4 = 0, as in the GR-SM ledger Q16).
#   CONTROLS: with d/dgamma != 0, Gauss's law and Ampere's law each pick up a
#   term from V; with u4 != 0 and J4 depending on gamma, 4D charge is not
#   conserved (Eq 72's extra term).
#   D. Comparison with the Book's equations as digitised (slips noted; some may be
#      OCR artefacts of the conversion, not errors in print).
#
# Premises / inputs:
#   F = dA on the 5D manifold (Report Eq 66; dF = 0 then holds identically).
#   ANSATZ: the source equations dF = (4 pi/c) J (Weyl/Maxwell action; E3 derives
#     them from the action and checks the coefficient). Here they define J.
#   CONTEXT: d/dgamma = 0 for the fields; u4 = 0 for J4.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


c, a0 = var('c a0', domain='positive')
t, y1, y2, y3, gm = var('t y1 y2 y3 gm', domain='real')   # gm = gamma (mass density)
args = (t, y1, y2, y3, gm)
sp = [y1, y2, y3]


def d(f, j):
    """d/dx^j in the Report's convention: x0 = ict, x4 = gamma/a0."""
    if j == 0:
        return -I / c * diff(f, t)
    if j == 4:
        return a0 * diff(f, gm)
    return diff(f, sp[j - 1])


grad = lambda f: [diff(f, s) for s in sp]
div = lambda v: sum(diff(v[a], sp[a]) for a in range(3))
curl = lambda v: [diff(v[2], y2) - diff(v[1], y3), diff(v[0], y3) - diff(v[2], y1),
                  diff(v[1], y1) - diff(v[0], y2)]


def Fmat(E, B, V0, V):
    F = matrix(SR, 5, 5)
    for a in range(3):
        F[0, a + 1] = I * E[a]
        F[a + 1, 4] = V[a]
    F[0, 4] = I * V0
    F[1, 2], F[1, 3], F[2, 3] = B[2], -B[1], B[0]
    return F - F.transpose()


print("=" * 70)
print("seven_to_four_maxwell.sage")
print("=" * 70)

# generic fields (no potential): identify what each Bianchi component says
E = [function('E%d' % a)(*args) for a in (1, 2, 3)]
B = [function('B%d' % a)(*args) for a in (1, 2, 3)]
V = [function('V%d' % a)(*args) for a in (1, 2, 3)]
V0 = function('V0')(*args)
F = Fmat(E, B, V0, V)


def bianchi(F, j, k, l):
    return d(F[k, l], j) + d(F[l, j], k) + d(F[j, k], l)


print("\n(A) Bianchi dF = 0: ten components = four field equations")
cE, cB, cV = curl(E), curl(B), curl(V)
eq_a = div(B)
eq_b = [cE[a] + diff(B[a], t) / c for a in range(3)]
eq_f = [cV[a] + a0 * diff(B[a], gm) for a in range(3)]
eq_g = [grad(V0)[a] + diff(V[a], t) / c - a0 * diff(E[a], gm) for a in range(3)]
cyc = {0: (2, 3), 1: (3, 1), 2: (1, 2)}          # spatial index a <-> plane (b, c)
ok("(1,2,3): [a] div B", zero(bianchi(F, 1, 2, 3) - eq_a))
ok("(0,b,c): -i [b]_a, i.e. curl E + (1/c) dB/dt (3 components)",
   all(zero(bianchi(F, 0, *cyc[a]) + I * eq_b[a]) for a in range(3)))
ok("(b,c,4): [f]_a, i.e. curl V + a0 dB/dgamma (3 components)",
   all(zero(bianchi(F, cyc[a][0], cyc[a][1], 4) - eq_f[a]) for a in range(3)))
ok("(0,a,4): -i [g]_a, i.e. grad V0 + (1/c) dV/dt - a0 dE/dgamma (3 components; Ross-corrected sign)",
   all(zero(bianchi(F, 0, a + 1, 4) + I * eq_g[a]) for a in range(3)))
ok("these 10 are all the independent components of dF in 5D (C(5,3) = 10)",
   binomial(5, 3) == 1 + 3 + 3 + 3)

# with potentials, all vanish identically
Phi = function('Phi')(*args)
Av = [function('Q%d' % a)(*args) for a in (1, 2, 3)]
A4 = function('A4')(*args)
A = [I * Phi] + Av + [A4]
FA = matrix(SR, 5, 5, lambda j, k: d(A[k], j) - d(A[j], k))
EA = [-I * FA[0, a + 1] for a in range(3)]
BA = [FA[2, 3], -FA[1, 3], FA[1, 2]]
V0A = -I * FA[0, 4]
VA = [FA[a + 1, 4] for a in range(3)]
ok("F = dA: E = -grad Phi - (1/c) dA/dt, B = curl A, V0 = -(1/c) dA4/dt - a0 dPhi/dgamma, V = grad A4 - a0 dA/dgamma",
   all(zero(EA[a] - (-grad(Phi)[a] - diff(Av[a], t) / c)) for a in range(3))
   and all(zero(BA[a] - curl(Av)[a]) for a in range(3))
   and zero(V0A - (-diff(A4, t) / c - a0 * diff(Phi, gm)))
   and all(zero(VA[a] - (grad(A4)[a] - a0 * diff(Av[a], gm))) for a in range(3)))
ok("F = dA: all ten Bianchi components vanish identically",
   all(zero(bianchi(FA, j, k, l)) for j in range(5) for k in range(j + 1, 5) for l in range(k + 1, 5)))

print("\n(B) Source equations dF_jk/dx_k = (4 pi/c) J_j: five components = three equations")
rho = function('rho')(*args)
Jv = [function('J%d' % a)(*args) for a in (1, 2, 3)]
J4 = function('J4')(*args)
J = [I * c * rho] + Jv + [J4]
divF = [sum(d(F[j, k], k) for k in range(5)) for j in range(5)]
eq_c = [cB[a] - diff(E[a], t) / c + a0 * diff(V[a], gm) for a in range(3)]
eq_d = div(E) + a0 * diff(V0, gm)
eq_h = div(V) + diff(V0, t) / c
ok("j = 0: (i)([d] - 4 pi rho), i.e. div E + a0 dV0/dgamma = 4 pi rho",
   zero(divF[0] - 4 * pi / c * J[0] - I * (eq_d - 4 * pi * rho)))
ok("j = a: [c], i.e. curl B - (1/c) dE/dt + a0 dV/dgamma = (4 pi/c) J (3 components)",
   all(zero(divF[a + 1] - 4 * pi / c * J[a + 1] - (eq_c[a] - 4 * pi / c * Jv[a])) for a in range(3)))
ok("j = 4: -([h] + (4 pi/c) J4), i.e. div V + (1/c) dV0/dt = -(4 pi/c) J4",
   zero(divF[4] - 4 * pi / c * J[4] + (eq_h + 4 * pi / c * J4)))
dd = sum(d(divF[j], j) for j in range(5))
ok("d_j d_k F_jk = 0 identically (antisymmetry): so d_j J_j = 0 is forced", zero(dd))
cont = diff(rho, t) + div(Jv) + a0 * diff(J4, gm)
ok("d_j J_j = drho/dt + div J + a0 dJ4/dgamma: [e] = Report Eq 72",
   zero(sum(d(J[j], j) for j in range(5)) - cont))
print("  Count: Bianchi gives [a] [b] [f] [g], sources give [c] [d] [h]: seven equations.")

print("\n(C) Reduction: fields independent of gamma (mass density held fixed)")
Er = [function('e%d' % a)(t, *sp) for a in (1, 2, 3)]
Br = [function('b%d' % a)(t, *sp) for a in (1, 2, 3)]
Vr = [function('v%d' % a)(t, *sp) for a in (1, 2, 3)]
V0r = function('v0')(t, *sp)
rr = function('r')(t, *sp)
Jr = [function('j%d' % a)(t, *sp) for a in (1, 2, 3)]
J4r = function('j4')(t, *sp)
Fr = Fmat(Er, Br, V0r, Vr)
cEr, cBr = curl(Er), curl(Br)
maxwell = {
    'Gauss': div(Er) - 4 * pi * rr,
    'no monopole': div(Br),
    'Faraday': [cEr[a] + diff(Br[a], t) / c for a in range(3)],
    'Ampere-Maxwell': [cBr[a] - diff(Er[a], t) / c - 4 * pi / c * Jr[a] for a in range(3)],
}
Jfull = [I * c * rr] + Jr + [J4r]
divFr = [sum(d(Fr[j, k], k) for k in range(5)) - 4 * pi / c * Jfull[j] for j in range(5)]
ok("[d] -> Gauss: div E = 4 pi rho, exactly (no V term)", zero(divFr[0] - I * maxwell['Gauss']))
ok("[a] -> div B = 0, exactly", zero(bianchi(Fr, 1, 2, 3) - maxwell['no monopole']))
ok("[b] -> Faraday, exactly",
   all(zero(bianchi(Fr, 0, *cyc[a]) + I * maxwell['Faraday'][a]) for a in range(3)))
ok("[c] -> Ampere-Maxwell: curl B - (1/c) dE/dt = (4 pi/c) J, exactly (no V term)",
   all(zero(divFr[a + 1] - maxwell['Ampere-Maxwell'][a]) for a in range(3)))
fourMax = [maxwell['Gauss'], maxwell['no monopole']] + maxwell['Faraday'] + maxwell['Ampere-Maxwell']
ok("V0, V appear in none of Maxwell's four: the V-sector decouples (V = 0 not needed)",
   all(not SR(e).has(f) for e in fourMax for f in [V0r] + Vr))
ok("[f], [g] -> curl V = 0, grad V0 + (1/c) dV/dt = 0: E, B absent (decoupled both ways)",
   all(not SR(bianchi(Fr, cyc[a][0], cyc[a][1], 4)).has(f) and not SR(bianchi(Fr, 0, a + 1, 4)).has(f)
       for a in range(3) for f in Er + Br))
# charge conservation from Gauss + Ampere-Maxwell alone
cons = diff(maxwell['Gauss'], t) / (4 * pi) + c / (4 * pi) * div(maxwell['Ampere-Maxwell'])
ok("d/dt(Gauss) + c div(Ampere-Maxwell) = -(4 pi)(drho/dt + div J): continuity follows from [c], [d]",
   zero(cons + diff(rr, t) + div(Jr)))
ok("[e] with d/dgamma = 0 is the classical drho/dt + div J = 0 (J4 drops out)",
   zero(sum(d(Jfull[j], j) for j in range(5)) - (diff(rr, t) + div(Jr))))
u4 = var('u4', domain='real')
ok("J4 = rho u4 (Report convention J = rho dx/dt): u4 = 0 => J4 = 0 for every rho",
   zero((rr * u4).subs(u4=0)))

# decoupled sector from potentials independent of gamma
Phr = function('ph')(t, *sp)
Qr = [function('q%d' % a)(t, *sp) for a in (1, 2, 3)]
A4r = function('a4')(t, *sp)
Ar = [I * Phr] + Qr + [A4r]
FAr = matrix(SR, 5, 5, lambda j, k: d(Ar[k], j) - d(Ar[j], k))
V0p = -I * FAr[0, 4]
Vp = [FAr[a + 1, 4] for a in range(3)]
ok("d/dgamma = 0: V0 = -(1/c) dA4/dt, V = grad A4 (the V-sector is one scalar A4)",
   zero(V0p + diff(A4r, t) / c) and all(zero(Vp[a] - grad(A4r)[a]) for a in range(3)))
box = sum(diff(A4r, s, 2) for s in sp) - diff(A4r, t, 2) / c ** 2
ok("[h] becomes the wave equation lap A4 - (1/c^2) d2A4/dt2 = -(4 pi/c) J4 (speed c; source 0 if u4 = 0)",
   zero(div(Vp) + diff(V0p, t) / c - box))
Lam = function('Lam')(t, *sp)
ok("a gauge function Lambda(t, x) independent of gamma leaves A4 unchanged (d4 Lambda = 0): V = 0 is a separate condition",
   zero(d(Lam, 4)))

print("\n  CONTROLS")
f0 = function('f0')(t, *sp)
V0c = gm * f0
eq_d_c = div(Er) + a0 * diff(V0c, gm)
ok("CONTROL: V0 = gamma f(x) (d/dgamma != 0) adds a0 f to Gauss's law",
   not zero(eq_d_c - div(Er)))
Vc = [gm * function('h%d' % a)(t, *sp) for a in (1, 2, 3)]
ok("CONTROL: V linear in gamma adds a0 dV/dgamma to Ampere-Maxwell",
   not zero(a0 * diff(Vc[0], gm)))
J4c = gm * u4 * rr
ok("CONTROL: u4 != 0 with J4 depending on gamma: 4D charge not conserved (extra a0 dJ4/dgamma)",
   not zero(a0 * diff(J4c, gm)))

print("\n(D) Comparison with the Book's printed equations (Williams 2011, Eqs 11.4-11.8)")
print("  Book 11.8 [a] [b] [e] [f] [h] agree with (A)-(B) above (Book V4 = Report V0).")
print("  Book 11.8 [g] 'grad V4 + (1/c) dV/dt = a0 dE/dy' agrees with (A) (Ross-corrected sign).")
print("  Slips in the digitised Book text (OCR conversion; some may be conversion")
print("  artefacts, not print errors; none affects the physics):")
print("   - 11.6/11.8[d]: '4 pi rho / c' should read '4 pi rho' (from j = 0 above; the c")
print("     cancels against J0 = i c rho).")
print("   - 11.6 third line: '(c/4pi) J4' should read '-(4 pi/c) J4' (11.8[h] has it right).")
print("   - 11.8[c] omits the '+ a0 dV/dy' that 11.6 carries (correct only at d/dy = 0).")
print("   - 11.4 fourth line 'div V + a0 dE/dy = 0' mixes a scalar and a vector; the")
print("     equation meant is [g], and the fragment after 11.4 shows '+ a0 dE/dy', the")
print("     uncorrected 68d sign. 11.8[g] is correct.")
ok("Gauss coefficient: from j = 0, J0 = i c rho gives 4 pi rho, not 4 pi rho / c",
   zero(4 * pi / c * (I * c * rr) - 4 * pi * I * rr))

print("\nAll checks passed.")
