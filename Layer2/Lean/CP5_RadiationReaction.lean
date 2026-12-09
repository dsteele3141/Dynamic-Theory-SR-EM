/-
  CP5 — Radiation reaction (classic problem 5: Abraham–Lorentz–Dirac)

  Supplementary Materials (SR-EM): step [E8], Sec. S3 (code index: Sec. S8).

  SOURCE (primary): P. E. Williams, LA-8370-MS (LASL, 1980): first law dU = φ dS + F·dx with
  dS = dτ ≥ 0; the Lorentz force from its work term (Layer2/Sage/first_law_lorentz_force.sage).
  Companion Sage script: Layer2/Sage/cp5_radiation_reaction.sage ([R1]–[R6]).

  Inputs (c = 1, signature (+,−) on the 1+1 slice; τ₀ = 2q²/(3m)):
    context        — ALD as momentum balance (Dirac 1938); 1D form m w = f + m τ₀ w′, w = h′.
    identification — entropy = proper time.
    premise        — the first-law force is a function of the state (x, u) (second order).
    premise        — dS ≥ 0 (one time orientation, problem 3).

  Results:
    [R1] a·a = −(α² + β² + δ²) ≤ 0 for a ⊥ u: Larmor power is a square, P ≥ 0;
         u·ȧ + a·a = 0, so the self-force keeps u·u = 1.
    [R2] runaway w = A₀ e^{s/τ₀} solves the force-free ALD and is unbounded;
         Dirac's pre-acceleration constant C = ∫₀ᵀ e^{−s/τ₀} f > 0 for a positive pulse.
    [R3] uniqueness: a first-order coefficient that makes the residual O(ε²) is unique (G = G_LL);
         LL w = f + τ₀ f′ leaves residual −τ₀² f″; for a cubic f the critical-manifold series
         f + τ₀ f′ + τ₀² f″ + τ₀³ f‴ solves ALD exactly.
    [R5] reversal: the reversed motion obeys ALD with −τ₀.
    [R6] c τ₀ / ƛ_C = 2α/3 and E_cl / E_S = 3/(2α) ≈ 206.
  Not in Lean: the general 4D LL identity and the synchrotron check (Sage only).
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace DTWilliams.RadiationReaction

open Real Filter

/-- Minkowski product on the 1+3 slice, signature (+,−,−,−). -/
def mdot (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3

/-! ### [R1] Larmor power is a square -/

/-- For u = (cosh r, sinh r, 0, 0) every a with u·a = 0 has this form, and a·a ≤ 0. -/
theorem accel_spacelike (r al be de : ℝ) :
    mdot ![al * sinh r, al * cosh r, be, de] ![al * sinh r, al * cosh r, be, de]
      = -(al ^ 2 + be ^ 2 + de ^ 2) := by
  have h := cosh_sq_sub_sinh_sq r
  simp [mdot]
  nlinarith [h]

theorem orthogonal (r al be de : ℝ) :
    mdot ![cosh r, sinh r, 0, 0] ![al * sinh r, al * cosh r, be, de] = 0 := by
  simp [mdot]; ring

/-- Larmor power P = −m τ₀ a·a is non-negative for τ₀ ≥ 0. -/
theorem larmor_nonneg {m τ0 : ℝ} (hm : 0 ≤ m) (hτ : 0 ≤ τ0) (r al be de : ℝ) :
    0 ≤ -m * τ0 * mdot ![al * sinh r, al * cosh r, be, de] ![al * sinh r, al * cosh r, be, de] := by
  rw [accel_spacelike]
  have : 0 ≤ al ^ 2 + be ^ 2 + de ^ 2 := by positivity
  nlinarith [mul_nonneg hm hτ]

/-- 1D: with u = (cosh h, sinh h), a = w (sinh h, cosh h), ȧ = w′ (sinh h, cosh h) + w² (cosh h, sinh h),
u·ȧ + a·a = 0, so the ALD self-force m τ₀ (ȧ + (a·a) u) is orthogonal to u. -/
theorem self_force_orthogonal (h w w1 : ℝ) :
    (cosh h * (w1 * sinh h + w ^ 2 * cosh h) - sinh h * (w1 * cosh h + w ^ 2 * sinh h))
      + ((w * sinh h) ^ 2 - (w * cosh h) ^ 2) = 0 := by
  have := cosh_sq_sub_sinh_sq h
  nlinarith [this]

/-- …and in 1D the self-force is m τ₀ w′ (sinh h, cosh h): ALD reads m w = f + m τ₀ w′. -/
theorem self_force_1d (h w w1 : ℝ) :
    (w1 * sinh h + w ^ 2 * cosh h) + ((w * sinh h) ^ 2 - (w * cosh h) ^ 2) * cosh h = w1 * sinh h ∧
    (w1 * cosh h + w ^ 2 * sinh h) + ((w * sinh h) ^ 2 - (w * cosh h) ^ 2) * sinh h = w1 * cosh h := by
  have := cosh_sq_sub_sinh_sq h
  constructor
  · linear_combination (-(w ^ 2 * cosh h)) * this
  · linear_combination (-(w ^ 2 * sinh h)) * this

/-! ### [R2] Runaways and pre-acceleration -/

/-- The runaway w = A₀ e^{s/τ₀} solves the force-free ALD w = τ₀ w′. -/
theorem runaway_solves (A0 : ℝ) {τ0 : ℝ} (hτ : τ0 ≠ 0) (s : ℝ) :
    HasDerivAt (fun t => A0 * exp (t / τ0)) (A0 * exp (s / τ0) / τ0) s ∧
      A0 * exp (s / τ0) = τ0 * (A0 * exp (s / τ0) / τ0) := by
  refine ⟨?_, by field_simp⟩
  have h1 : HasDerivAt (fun t : ℝ => t / τ0) (1 / τ0) s := by
    simpa using (hasDerivAt_id s).div_const τ0
  have h2 := (h1.exp).const_mul A0
  convert h2 using 1
  field_simp

/-- The runaway is unbounded: w → ∞ as s → ∞ (A₀ > 0, τ₀ > 0). -/
theorem runaway_unbounded {A0 τ0 : ℝ} (hA : 0 < A0) (hτ : 0 < τ0) :
    Tendsto (fun t => A0 * exp (t / τ0)) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => t / τ0) atTop atTop :=
    tendsto_id.atTop_div_const hτ
  exact (tendsto_exp_atTop.comp h1).const_mul_atTop hA

/-- Pre-acceleration: for the pulse f = f₀ s² (T − s)² on [0, T], Dirac's constant
C = ∫₀ᵀ e^{−s/τ₀} f(s) ds is positive, so w(s) = C e^{s/τ₀}/(m τ₀) ≠ 0 before the pulse. -/
theorem preaccel_pos {f0 T τ0 : ℝ} (hf : 0 < f0) (hT : 0 < T) :
    0 < ∫ s in (0 : ℝ)..T, exp (-s / τ0) * (f0 * s ^ 2 * (T - s) ^ 2) := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable
    fun_prop
  · intro s hs
    have h1 : 0 < s := hs.1
    have h2 : 0 < T - s := by linarith [hs.2]
    positivity
  · exact hT

/-! ### [R3] Landau–Lifshitz is the unique first-order state-function force -/

/-- If ε (G − G_LL) + ε² K = O(ε²) for all ε, then G = G_LL. -/
theorem unique_first_order {G GLL K C : ℝ}
    (h : ∀ ε : ℝ, |ε * (G - GLL) + ε ^ 2 * K| ≤ C * ε ^ 2) : G = GLL := by
  by_contra hne
  have hd : 0 < |G - GLL| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set M := |C| + |K| + 1 with hM
  have hMpos : 0 < M := by positivity
  set ε := |G - GLL| / (2 * M) with hε
  have hεpos : 0 < ε := by positivity
  have h1 := h ε
  have h2 : |ε * (G - GLL)| ≤ |ε * (G - GLL) + ε ^ 2 * K| + |ε ^ 2 * K| := by
    have := abs_sub (ε * (G - GLL) + ε ^ 2 * K) (ε ^ 2 * K)
    simpa using this
  rw [abs_mul, abs_of_pos hεpos, abs_mul, abs_of_nonneg (sq_nonneg ε)] at h2
  have hC : C * ε ^ 2 ≤ |C| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)
  have key : ε * |G - GLL| ≤ ε ^ 2 * (|C| + |K|) := by nlinarith
  have key2 : |G - GLL| ≤ ε * (|C| + |K|) := by
    have := key; nlinarith [hεpos]
  have : ε * (|C| + |K|) < |G - GLL| := by
    rw [hε]
    have hK : 0 ≤ |C| + |K| := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- LL in 1D: w = (f + τ₀ f′)/m leaves the ALD residual w − τ₀ w′ − f/m = −τ₀² f″/m. -/
theorem ll_residual {f f1 f2 : ℝ → ℝ} {m τ0 s : ℝ} (hm : m ≠ 0)
    (hf : HasDerivAt f (f1 s) s) (hf1 : HasDerivAt f1 (f2 s) s) :
    HasDerivAt (fun t => (f t + τ0 * f1 t) / m) ((f1 s + τ0 * f2 s) / m) s ∧
      (f s + τ0 * f1 s) / m - τ0 * ((f1 s + τ0 * f2 s) / m) - f s / m = -(τ0 ^ 2 * f2 s) / m := by
  refine ⟨(hf.add (hf1.const_mul τ0)).div_const m, ?_⟩
  field_simp
  ring

/-- Critical manifold, cubic force: w = (f + τ₀ f′ + τ₀² f″ + τ₀³ f‴)/m solves ALD exactly. -/
theorem critical_series_cubic (c0 c1 c2 c3 m τ0 s : ℝ) (hm : m ≠ 0) :
    let f := fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
    let w := fun t : ℝ => (f t + τ0 * (c1 + 2 * c2 * t + 3 * c3 * t ^ 2)
        + τ0 ^ 2 * (2 * c2 + 6 * c3 * t) + τ0 ^ 3 * (6 * c3)) / m
    let w1 := (c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + τ0 * (2 * c2 + 6 * c3 * s)
        + τ0 ^ 2 * (6 * c3)) / m
    HasDerivAt w w1 s ∧ w s - τ0 * w1 = f s / m := by
  intro f w w1
  refine ⟨?_, ?_⟩
  · have : HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3
        + τ0 * (c1 + 2 * c2 * t + 3 * c3 * t ^ 2) + τ0 ^ 2 * (2 * c2 + 6 * c3 * t) + τ0 ^ 3 * (6 * c3))
        (c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + τ0 * (2 * c2 + 6 * c3 * s) + τ0 ^ 2 * (6 * c3)) s := by
      have := ((((((hasDerivAt_id s).const_mul c1).const_add c0).add
        (((hasDerivAt_pow 2 s).const_mul c2))).add ((hasDerivAt_pow 3 s).const_mul c3)).add
        (((((hasDerivAt_id s).const_mul (2 * c2)).const_add c1).add
          ((hasDerivAt_pow 2 s).const_mul (3 * c3))).const_mul τ0)).add
        ((((hasDerivAt_id s).const_mul (6 * c3)).const_add (2 * c2)).const_mul (τ0 ^ 2))
      have h := this.add_const (τ0 ^ 3 * (6 * c3))
      convert h using 1
      · funext t; simp
      · simp; ring
    exact this.div_const m
  · simp only [f, w, w1]
    field_simp
    ring

/-! ### [R5] Time reversal flips the sign of τ₀ -/

/-- Reversed motion k̃(s) = −k(−s): k̃′(s) = k′(−s) and k̃″(s) = −k″(−s). -/
theorem reversal_derivs {k k1 k2 : ℝ → ℝ} (hk : ∀ t, HasDerivAt k (k1 t) t)
    (hk1 : ∀ t, HasDerivAt k1 (k2 t) t) (s : ℝ) :
    HasDerivAt (fun r => -k (-r)) (k1 (-s)) s ∧ HasDerivAt (fun r => k1 (-r)) (-k2 (-s)) s := by
  constructor
  · have := ((hk (-s)).comp s (hasDerivAt_neg s)).neg
    rw [mul_neg_one, neg_neg] at this
    exact this
  · have := (hk1 (-s)).comp s (hasDerivAt_neg s)
    rw [mul_neg_one] at this
    exact this

/-- Hence the ALD residual with τ₀ at −s equals the ALD residual of the reversed motion with −τ₀
(retarded ↔ advanced); f is replayed backwards. -/
theorem reversal_ald (k1m k2m fm m τ0 : ℝ) :
    k1m - fm / m - τ0 * k2m = k1m - fm / m - (-τ0) * (-k2m) := by ring

/-! ### [R6] Scales -/

/-- With τ₀ = 2αħ/(3mc²): c τ₀ / (ħ/(mc)) = 2α/3. -/
theorem tau0_over_compton {α ħ m c : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) :
    c * (2 * α * ħ / (3 * m * c ^ 2)) / (ħ / (m * c)) = 2 * α / 3 := by
  field_simp

/-- E_cl / E_S = ħ / (m c² τ₀) = 3/(2α). -/
theorem field_ratio {α ħ m c : ℝ} (hα : α ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0) :
    ħ / (m * c ^ 2 * (2 * α * ħ / (3 * m * c ^ 2))) = 3 / (2 * α) := by
  field_simp

/-- Numerically 3/(2α) lies between 205 and 206 (α = 0.0072973525693, CODATA 2018). -/
theorem field_ratio_value :
    (205 : ℝ) < 3 / (2 * 0.0072973525693) ∧ 3 / (2 * 0.0072973525693) < (206 : ℝ) := by
  constructor <;> norm_num

end DTWilliams.RadiationReaction
