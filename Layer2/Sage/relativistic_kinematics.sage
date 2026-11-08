#!/usr/bin/env sage
# relativistic_kinematics - time dilation, contraction, simultaneity, velocity addition
# Supplementary Materials (SR-EM): step [S3], Sec. S4 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980), Eq (17) (arc length
#   ds = q0dot dt = c dt), Eqs (18)-(19) (x0 = ct; "This metric obviously reduces,
#   in the Euclidean limit of constant coefficients, to the metric of Minkowski's
#   space-time manifold"), p.62 ("Such a procedure only duplicates Einstein's
#   development ... the rigorous development will not be done here"). The Report
#   states no kinematic result; this script supplies them from the metric. The
#   identification proper time = arc length = scaled mechanical entropy is the
#   Layer-1 one (T1_6_stability_metric, arrow_of_time); the Minkowski form and
#   the boosts are from lorentz_group_covariance (S1).
#
# Claim checked (S3 of the SR-EM project): all of SR kinematics follows from the
# near-equilibrium metric with arc length measured by c.
#   A. Proper time: dtau = ds/c = dt sqrt(1 - v^2/c^2) on a worldline; invariant
#      under the boosts of S1; with tau the arc length (the entropy coordinate,
#      T1.6), the second law dS >= 0 is dtau >= 0 on timelike worldlines.
#   B. Time dilation: a clock moving at v ticks at dt/gamma, reciprocally (each
#      frame sees the other's clock slow, via the inverse boost). Twin effect: a
#      round trip accumulates less proper time than staying home, and the inertial
#      worldline MAXIMISES tau (the principle of increasing mechanical entropy
#      selects straight worldlines; second variation negative).
#   C. Relativity of simultaneity: events simultaneous in one frame are separated
#      by dt' = -gamma v dx/c^2 in the other.
#   D. Length contraction: a rod of rest length L0 measured with simultaneous ends
#      in the frame where it moves has L0/gamma; transverse lengths unchanged.
#   E. Velocity addition: two collinear boosts compose to one with
#      w = (u + v)/(1 + uv/c^2) (rapidities add); |u|, |v| < c gives |w| < c; c + v
#      gives c; transverse components pick up 1/(gamma_v (1 + u_x v/c^2)), with the
#      speed of light invariant in every direction.
#   F. CONTROLS: the Galilean limit (no dilation, no contraction, w = u + v, light
#      speed not invariant); a Euclidean (positive-definite) arc length in place of
#      the Lorentzian one makes moving clocks run FAST and turns the inertial path
#      into a MINIMUM of tau, so the entropy principle would select no motion: the
#      Lorentzian signature (T1.6) is load-bearing.
#
# Inputs: CONTEXT near equilibrium (constant coefficients); IDENTIFICATIONS the
#   stability form as metric, arc length measured by c, arc length = scaled
#   mechanical entropy (Layer 1). No new premise.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


c, L0, T = var('c L0 T', domain='positive')
v, u, uy, t, x, y, dt, dx = var('v u uy t x y dt dx', domain='real')
assume(v < c, v > -c, u < c, u > -c)
gam = lambda s: 1 / sqrt(1 - s ** 2 / c ** 2)


def boost(s):
    # (ct, x, y) -> (ct', x', y'), real Minkowski form (S1; equals the x0 = ict form)
    g = gam(s)
    return matrix(SR, [[g, -g * s / c, 0], [-g * s / c, g, 0], [0, 0, 1]])


eta = diagonal_matrix(SR, [1, -1, -1])


def zmat(Mx):
    return all(zero(e) for e in Mx.list())


print("=" * 70)
print("relativistic_kinematics.sage")
print("=" * 70)

print("\n(A) Proper time = arc length / c (Eq 17), invariant, monotone")
ds2 = c ** 2 * dt ** 2 - dx ** 2
ok("dx = v dt: dtau = ds/c = dt sqrt(1 - v^2/c^2) = dt/gamma",
   zero((ds2 / c ** 2).subs(dx=v * dt) - (dt / gam(v)) ** 2))
ok("the boost of S1 preserves the metric, so tau is the same in every frame",
   zmat(boost(v).T * eta * boost(v) - eta))
ok("timelike (|v| < c): dtau^2 > 0, so dtau = dS (scaled) >= 0 is the second law on the worldline",
   bool((1 - v ** 2 / c ** 2) > 0))

print("\n(B) Time dilation, reciprocity, the twin effect")
ev = vector(SR, [c * T, 0, 0])            # a tick of a clock at rest in frame S', proper time T
lab = boost(-v) * ev                       # S' moves at +v relative to S: S coordinates = boost(-v) S'
ok("a clock moving at v: proper interval T appears as dt = gamma T in the frame where it moves",
   zero(lab[0] / c - gam(v) * T) and zero(lab[1] - v * lab[0] / c))
back = boost(v) * vector(SR, [c * T, 0, 0])
ok("reciprocal: a clock at rest in S appears slow by the same gamma in S' (the inverse boost)",
   zero(back[0] / c - gam(v) * T))
D = var('D', domain='positive')
tau_trip = 2 * (D / v) / gam(v)
tau_home = 2 * D / v
ok("twin: out and back at v over distance D: tau_trip = tau_home sqrt(1 - v^2/c^2) < tau_home",
   zero(tau_trip - tau_home * sqrt(1 - v ** 2 / c ** 2)) and bool((tau_home - tau_trip).subs(v=QQ(1) / 2, D=1, c=1) > 0))
eps, s_ = var('eps s_', domain='real')
Tm = var('Tm', domain='positive')
# worldline x(t) = X t + eps sin(pi t/Tm) between fixed endpoints; tau(eps)
X = var('X', domain='real')
assume(X < c, X > -c)
vel = X + eps * pi / Tm * cos(pi * t / Tm)
integrand = sqrt(1 - vel ** 2 / c ** 2)
d1 = diff(integrand, eps).subs(eps=0)
d2 = diff(integrand, eps, 2).subs(eps=0)
I1 = integrate(d1.simplify_full(), t, 0, Tm)
I2 = integrate(d2.simplify_full(), t, 0, Tm)
ok("inertial worldline extremises tau (first variation zero for any fixed-endpoint wiggle)", zero(I1))
ok("and MAXIMISES it (second variation < 0): increasing entropy selects the straight worldline",
   bool(I2.subs(X=0, c=1, Tm=1) < 0) and bool(I2.subs(X=QQ(1) / 2, c=1, Tm=1) < 0))

print("\n(C) Relativity of simultaneity")
e1 = vector(SR, [0, 0, 0])
e2 = vector(SR, [0, dx, 0])
d_ = boost(v) * (e2 - e1)
ok("events simultaneous in S separated by dx: dt' = -gamma v dx/c^2 in S'",
   zero(d_[0] / c + gam(v) * v * dx / c ** 2))

print("\n(D) Length contraction")
# rod at rest in S' with ends at x' = 0 and L0; S' moves at v. In S, ends at time t:
# x' = gamma (x - v t)  =>  x = x'/gamma + v t
xe = lambda xp: xp / gam(v) + v * t
ok("rod of rest length L0 moving at v: simultaneous ends in S are L0/gamma apart",
   zero((xe(L0) - xe(0)) - L0 / gam(v)))
inv = boost(v) * vector(SR, [c * t, xe(L0), 0]) - boost(v) * vector(SR, [c * t, xe(0), 0])
ok("check through the boost: those two events are L0 apart in the rod's frame", zero(inv[1] - L0))
ok("transverse lengths are unchanged (y' = y)", zero((boost(v) * vector(SR, [0, 0, y]))[2] - y))

print("\n(E) Velocity addition")
w = (u + v) / (1 + u * v / c ** 2)
th1, th2 = var('th1 th2', domain='real')
br = lambda th: matrix(SR, [[cosh(th), -sinh(th), 0], [-sinh(th), cosh(th), 0], [0, 0, 1]])
ok("v = c tanh(th): gamma = cosh th ((1 - tanh^2) cosh^2 = 1, cosh > 0) and gamma v/c = sinh th, so boost(v) = br(th)",
   zero(((1 - tanh(th1) ** 2) * cosh(th1) ** 2 - 1).simplify_full()) and
   zero((cosh(th1) * tanh(th1) - sinh(th1)).simplify_full()))
ok("the Lorentzian boost preserves the metric in rapidity form too", zmat(br(th1).T * eta * br(th1) - eta))
ok("two collinear boosts compose to one: br(th1) br(th2) = br(th1 + th2)",
   all(bool(SR(e).expand_trig().simplify_full() == 0) for e in (br(th1) * br(th2) - br(th1 + th2)).list()))
ok("rapidities add: c tanh(th1 + th2) = addition of c tanh th1 and c tanh th2",
   zero((c * tanh(th1 + th2) - (c * tanh(th1) + c * tanh(th2)) / (1 + tanh(th1) * tanh(th2))).simplify_full()))
ok("|u|, |v| < c gives |w| < c: c^2 - w^2 = c^2 (c^2 - u^2)(c^2 - v^2)/(c^2 + uv)^2 > 0",
   zero(c ** 2 - w ** 2 - c ** 2 * (c ** 2 - u ** 2) * (c ** 2 - v ** 2) / (c ** 2 + u * v) ** 2))
ok("u = c gives w = c for any v: light speed is the same in both frames", zero(w.subs(u=c) - c))
# transverse: object velocity (u, uy) in S', S' moving at v along x
wx = (u + v) / (1 + u * v / c ** 2)
wy = uy / (gam(v) * (1 + u * v / c ** 2))
P4 = boost(-v) * vector(SR, [c, u, uy])     # (c dt, dx, dy) per unit S' time
ok("transverse: w = dx/dt from the boost gives w_x = (u + v)/(1 + uv/c^2), w_y = u_y/(gamma_v (1 + uv/c^2))",
   zero(P4[1] / P4[0] * c - wx) and zero(P4[2] / P4[0] * c - wy))
ok("and |w| = c whenever |u| = c in any direction (light-speed invariance)",
   zero((wx ** 2 + wy ** 2 - c ** 2).subs(uy=sqrt(c ** 2 - u ** 2))))

print("\n(F) CONTROLS")
cinf = var('cinf', domain='positive')
ok("Galilean limit c -> oo: no dilation, no contraction, w -> u + v",
   bool(limit(gam(v).subs(c=cinf), cinf=oo) == 1) and bool(limit(w.subs(c=cinf), cinf=oo) == u + v))
ok("Galilean addition does not keep light speed invariant: c + v != c", not zero((u + v).subs(u=c) - c))
# Euclidean arc length: ds^2 = c^2 dt^2 + dx^2
dtauE = sqrt(1 + v ** 2 / c ** 2)
ok("Euclidean arc length: (dtau/dt)^2 - 1 = +v^2/c^2 > 0 for v != 0, moving clocks would run FAST",
   zero(dtauE ** 2 - 1 - v ** 2 / c ** 2) and bool(dtauE.subs(v=QQ(1) / 2, c=1) > 1))
intE = sqrt(1 + vel ** 2 / c ** 2)
I2E = integrate(diff(intE, eps, 2).subs(eps=0).simplify_full(), t, 0, Tm)
ok("and the straight worldline would be a MINIMUM of tau: the entropy principle would select no motion",
   bool(I2E.subs(X=0, c=1, Tm=1) > 0))

print("\nAll checks passed.")
