#!/usr/bin/env sage
# doppler_aberration - relativistic Doppler shift and aberration of light
# Supplementary Materials (SR-EM): step [S4], Sec. S4 (code index: Sec. S8).
#
# Source (primary): P. E. Williams, LA-8370-MS (LASL, 1980): Eq 17 (arc length
#   measured by the one speed c of the integrating factor), x0 = ct (Eq 19), and
#   p.62, where the kinematics is deferred to Einstein. The Lorentz group is
#   checked in lorentz_group_covariance.sage (S1), the single c in
#   same_c_maxwell_mechanics.sage (E4), plane waves of the recovered Maxwell
#   equations in seven_to_four_maxwell.sage (E2).
#
# Claim checked (S4 of the SR-EM project):
#   A. A plane wave's phase k.x - omega t is Lorentz invariant, so
#      k^mu = (omega/c, k) is a 4-vector; for light it is null (omega = c|k|)
#      in every frame (the single c of E4).
#   B. Doppler: omega' = gam omega (1 - beta cos th); longitudinal
#      sqrt((1-beta)/(1+beta)); TRANSVERSE (th' = 90 deg in the receiver frame)
#      omega' = omega/gam: time dilation (S3), absent in Newtonian kinematics.
#   C. Aberration: cos th' = (cos th - beta)/(1 - beta cos th),
#      tan(th'/2) = sqrt((1+beta)/(1-beta)) tan(th/2); stellar aberration
#      sin(th - th') -> beta sin th to first order (Bradley's constant).
#   D. Photon momentum p = hbar k transforms with the same law as a massless
#      particle's (E, p) (S2), and gam omega (1 - beta cos th) = the frequency
#      that makes the wave's E/omega invariant (Planck's hbar is frame-free).
#   E. Numbers: Ives-Stilwell (1938, beta = 0.005) second-order shift
#      beta^2/2 = 1.25e-5 of the mean of the forward/backward lines; Bradley:
#      Earth's v = 29.8 km/s gives 20.5 arcsec.
#   CONTROLS: Galilean kinematics (1/c -> 0 in the boost, first-order Doppler
#   only) gives no transverse shift and no second-order Ives-Stilwell term.
#
# Inputs: the Lorentz group of the near-equilibrium metric (S1) and the single c
#   (E4); no new input.

from sage.all import *


def ok(label, cond):
    cond = bool(cond)
    print("  [%s] %s" % ("PASS" if cond else "FAIL", label))
    assert cond, "ASSERTION FAILED: " + label


def zero(e):
    return bool(SR(e).expand().simplify_full() == 0)


c = var('c', domain='positive')
beta = var('beta', domain='real')
assume(beta > 0, beta < 1)
gam = 1 / sqrt(1 - beta ** 2)
th = var('th', domain='real')
assume(th > 0, th < pi)
w, t, x, y, z = var('w t x y z', domain='real')

print("=" * 70)
print("doppler_aberration.sage")
print("=" * 70)

# boost along x with velocity beta c (S1)
eta = diagonal_matrix(QQ, [1, -1, -1, -1])
Lb = matrix(SR, [[gam, -gam * beta, 0, 0], [-gam * beta, gam, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
ok("boost is a Lorentz transformation: L^T eta L = eta",
   all(zero(e) for e in (Lb.transpose() * eta * Lb - eta).list()))

# ---------------------------------------------------------------------------
print("\n(A) Phase invariance and the null wave 4-vector")
kv = vector(SR, [w / c, w / c * cos(th), w / c * sin(th), 0])        # light: |k| = w/c
xv = vector(SR, [c * t, x, y, z])
phase = kv * eta * xv                                                # w t - k.x
kp = Lb * kv
xp = Lb * xv
ok("phase k_mu x^mu is the same in both frames", zero(kp * eta * xp - phase))
ok("k is null in the original frame (omega = c|k|)", zero(kv * eta * kv))
ok("k' is null in the moving frame: the same c for light in every frame (E4)", zero(kp * eta * kp))

# ---------------------------------------------------------------------------
print("\n(B) Doppler")
wp = c * kp[0]
ok("omega' = gam omega (1 - beta cos th)", zero(wp - gam * w * (1 - beta * cos(th))))
ok("longitudinal (th = 0): omega'/omega = sqrt((1 - beta)/(1 + beta))",
   zero((wp / w).subs(th=0) ** 2 - (1 - beta) / (1 + beta)))
costhp = kp[1] / kp[0]
ok("aberration: cos th' = (cos th - beta)/(1 - beta cos th)",
   zero(costhp - (cos(th) - beta) / (1 - beta * cos(th))))
# transverse in the receiver frame: th' = 90 deg  <=>  cos th = beta
ok("transverse (th' = 90 deg, cos th = beta): omega' = omega/gam (time dilation, S3)",
   zero(costhp.subs(th=arccos(beta))) and zero(wp.subs(th=arccos(beta)) - w / gam))

# ---------------------------------------------------------------------------
print("\n(C) Aberration")
thp = arccos((cos(th) - beta) / (1 - beta * cos(th)))
half = tan(th / 2) * sqrt((1 + beta) / (1 - beta))
ok("tan(th'/2) = sqrt((1+beta)/(1-beta)) tan(th/2) (numerical, 5 angles x 3 speeds, rel. 1e-10)",
   all(abs(N(tan(thp / 2).subs(th=a, beta=b) / half.subs(th=a, beta=b)) - 1) < 1e-10
       for a in [0.3, 0.9, 1.5, 2.2, 2.9] for b in [0.01, 0.5, 0.95]))
cthp = (cos(th) - beta) / (1 - beta * cos(th))
ok("stellar aberration: d(cos th')/d beta = -sin^2 th at beta = 0, i.e. th' - th = beta sin th + O(beta^2)",
   zero(diff(cthp, beta).subs(beta=0) + sin(th) ** 2) and zero(cthp.subs(beta=0) - cos(th)))

# ---------------------------------------------------------------------------
print("\n(D) Photon = massless particle (S2)")
hb = var('hb', domain='positive')
P = hb * kv                                                          # (E/c, p) = hbar k
Pp = Lb * P
ok("p = hbar k: E^2 = (pc)^2 in both frames (m = 0 of S2)",
   zero(P * eta * P) and zero(Pp * eta * Pp))
ok("E'/omega' = E/omega = hbar (hbar is frame-free; Doppler = energy transformation)",
   zero(c * Pp[0] / wp - hb))

# ---------------------------------------------------------------------------
print("\n(E) Numbers")
b_is = 0.005
fwd = 1 / sqrt(1 - b_is ** 2) * (1 - b_is)        # source moving away / towards, observed along the line
bwd = 1 / sqrt(1 - b_is ** 2) * (1 + b_is)
mean_shift = (1 / fwd + 1 / bwd) / 2 - 1          # mean of the two observed wavelengths, relative
ok("Ives-Stilwell (beta = 0.005): mean wavelength shift = beta^2/2 = 1.25e-5 (to 1e-9)",
   abs(mean_shift - b_is ** 2 / 2) < 1e-9)
vE = 29.78e3
cSI = 299792458.0
arcsec = vE / cSI * 180 / float(pi) * 3600
ok("Bradley: Earth's 29.8 km/s gives 20.5 arcsec aberration", abs(arcsec - 20.49) < 0.05)

# ---------------------------------------------------------------------------
print("\n(F) CONTROL: Galilean kinematics")
# Galilean: t' = t, x' = x - v t; the phase invariant gives omega' = omega - k.v
wG = w - beta * c * (w / c) * cos(th)
ok("Galilean Doppler omega' = omega (1 - beta cos th): first order agrees with SR",
   zero(taylor(wp, beta, 0, 1) - wG))
ok("Galilean transverse (cos th = 0 in both frames) shift is zero; SR gives omega/gam != omega",
   zero(wG.subs(th=pi / 2) - w) and not zero(w / gam - w))
mean_G = ((1 + b_is) + (1 - b_is)) / 2 - 1        # moving source, classical: lambda0 (1 +- beta)
ok("Galilean moving source: mean shift 0, so Ives-Stilwell's beta^2/2 distinguishes the two",
   abs(mean_G) < 1e-15 and abs(mean_G - mean_shift) > 1e-6)

print("\nAll checks passed.")
