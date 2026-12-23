/-
  Written for the SR-EM Explainer (page 1), 2026-12-23. NOT part of release v1.
  `work_term_affine` in RelativisticLorentzUniqueness.lean asks for a kinetic term that is C^2 at every
  velocity. The relativistic one, -mc^2 sqrt(1 - |v|^2/c^2), is C^2 only for |v| < c.
  1. `kinetic_not_contDiff`: it is not C^2 (not even differentiable) on the whole line.
  2. `kinetic_contDiffOn`: it is C^2 on the ball |v| < c.
  3. `work_term_affine_on`: the uniqueness result on any open convex set of velocities containing 0.
  4. `work_term_affine_relativistic`: 3 applied to DT's kinetic term.
  5. `accel_coeff_at`: the release's `accel_coeff_is_hessian`, asking for smoothness at one state only.
-/
import Layer2.Lean.RelativisticLorentzUniqueness
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace ExplainerForce

/-- One space dimension, units m = c = 1. -/
theorem kinetic_not_contDiff : ¬ ContDiff ℝ 2 (fun v : ℝ => -Real.sqrt (1 - v ^ 2)) := by
  intro h
  have hd : DifferentiableAt ℝ (fun v : ℝ => -Real.sqrt (1 - v ^ 2)) 1 :=
    (h.differentiable (by norm_num)) 1
  have hs : DifferentiableAt ℝ (fun v : ℝ => Real.sqrt (1 - v ^ 2)) 1 := by
    simpa using hd.neg
  -- g(v)^2 = 1 - v^2 on [-1,1]; differentiating at 1 from the left gives 0 = -2
  have h2 := hs.hasDerivAt.pow 2
  have h3 : HasDerivWithinAt (fun v : ℝ => 1 - v ^ 2) (-2) (Set.Icc 0 1) 1 := by
    have := ((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).hasDerivWithinAt (s := Set.Icc (0:ℝ) 1)
    simpa using this
  have h4 : HasDerivWithinAt (fun v : ℝ => 1 - v ^ 2) 0 (Set.Icc 0 1) 1 := by
    have h5 := h2.hasDerivWithinAt (s := Set.Icc (0:ℝ) 1)
    refine (h5.congr_deriv (by simp)).congr ?_ ?_
    · intro v hv
      have : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      simp [Real.sq_sqrt this]
    · simp
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0:ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num) 1 (by norm_num)
  have := hu.eq_deriv _ h3 h4
  norm_num at this

variable {E : Type*} [NormedAddCommGroup E]

theorem kinetic_contDiffOn [InnerProductSpace ℝ E] {m c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ 2 (fun v : E => -(m * c ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2))
      (Metric.ball 0 c) := by
  refine contDiffOn_const.mul (ContDiffOn.sqrt ?_ ?_)
  · exact (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)).contDiffOn
  · intro v hv
    have hv' : ‖v‖ < c := by simpa using hv
    have : ‖v‖ ^ 2 / c ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hv' (norm_nonneg _) (by norm_num)
    exact (sub_pos.mpr this).ne'

/-- At a fixed event, let g0 be the kinetic term and g1 the work term as functions of velocity on an
open convex set U of allowed velocities, 0 ∈ U. If the acceleration coefficient of the Euler-Lagrange
expression of g0 + g1 (its velocity Hessian) is that of g0 alone, then g1 is affine on U. -/
theorem work_term_affine_on [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U)
    (h0 : (0 : E) ∈ U) {g0 g1 : E → ℝ} (d0 : ContDiffOn ℝ 2 g0 U) (d1 : ContDiffOn ℝ 2 g1 U)
    (H : ∀ v ∈ U, fderiv ℝ (fderiv ℝ (fun w => g0 w + g1 w)) v = fderiv ℝ (fderiv ℝ g0) v)
    {v : E} (hv : v ∈ U) : g1 v = g1 0 + fderiv ℝ g1 0 v := by
  have D0 : ∀ w ∈ U, DifferentiableAt ℝ g0 w := fun w hw =>
    (d0.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
  have D1 : ∀ w ∈ U, DifferentiableAt ℝ g1 w := fun w hw =>
    (d1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
  have DD0 : ∀ w ∈ U, DifferentiableAt ℝ (fderiv ℝ g0) w := fun w hw =>
    ((d0.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hw)
  have DD1 : ∀ w ∈ U, DifferentiableAt ℝ (fderiv ℝ g1) w := fun w hw =>
    ((d1.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds hw)
  have hz : ∀ w ∈ U, fderiv ℝ (fderiv ℝ g1) w = 0 := by
    intro w hw
    have he : fderiv ℝ (fun w => g0 w + g1 w) =ᶠ[nhds w] fun w => fderiv ℝ g0 w + fderiv ℝ g1 w := by
      filter_upwards [hU.mem_nhds hw] with y hy
      exact fderiv_fun_add (D0 y hy) (D1 y hy)
    have := H w hw
    rw [he.fderiv_eq, fderiv_fun_add (DD0 w hw) (DD1 w hw)] at this
    exact add_eq_left.mp this
  have hconst : ∀ w ∈ U, fderiv ℝ g1 w = fderiv ℝ g1 0 := fun w hw =>
    hc.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (DD1 y hy).differentiableWithinAt)
      (fun y hy => by rw [fderivWithin_of_isOpen hU hy]; exact hz y hy) hw h0
  have hk := hc.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun w => g1 w - fderiv ℝ g1 0 w)
      (fun y hy => ((D1 y hy).sub (fderiv ℝ g1 0).differentiableAt).differentiableWithinAt)
      (fun y hy => by
        rw [fderivWithin_of_isOpen hU hy, fderiv_fun_sub (D1 y hy) (fderiv ℝ g1 0).differentiableAt,
          ContinuousLinearMap.fderiv, hconst y hy, sub_self]) hv h0
  simp at hk
  linarith

theorem work_term_affine_relativistic [InnerProductSpace ℝ E] {m c : ℝ} (hc : 0 < c) {g1 : E → ℝ}
    (d1 : ContDiffOn ℝ 2 g1 (Metric.ball 0 c))
    (H : ∀ v ∈ Metric.ball (0 : E) c,
      fderiv ℝ (fderiv ℝ (fun w => -(m * c ^ 2) * Real.sqrt (1 - ‖w‖ ^ 2 / c ^ 2) + g1 w)) v
        = fderiv ℝ (fderiv ℝ (fun w => -(m * c ^ 2) * Real.sqrt (1 - ‖w‖ ^ 2 / c ^ 2))) v)
    {v : E} (hv : ‖v‖ < c) : g1 v = g1 0 + fderiv ℝ g1 0 v :=
  work_term_affine_on Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self hc)
    (kinetic_contDiffOn hc) d1 H (by simpa using hv)

open DTWilliams.LorentzUniqueness in
/-- If the Euler-Lagrange expression of L along every path through the state (x, v) is K a + f, with K
linear and f free of the acceleration a, the velocity Hessian of L at (x, v) is K. -/
theorem accel_coeff_at [NormedSpace ℝ E] (L : E × E → ℝ) (x v : E)
    (hG : DifferentiableAt ℝ (dv L) (x, v)) (K : E →L[ℝ] (E →L[ℝ] ℝ)) (f : E →L[ℝ] ℝ)
    (H : ∀ a, deriv (fun s => dv L (path x v a s)) 0 - dx L (x, v) = K a + f) :
    fderiv ℝ (fun w => dv L (x, w)) v = K := by
  set G' := fderiv ℝ (dv L) (x, v) with hG'
  have hd : ∀ a, deriv (fun s => dv L (path x v a s)) 0 = G' (v, a) := by
    intro a
    have hf : HasFDerivAt (dv L) G' (path x v a 0) := by
      rw [path_zero]; exact hG.hasFDerivAt
    exact (hf.comp_hasDerivAt (0 : ℝ) (path_deriv x v a)).deriv
  have key : ∀ a, G' (0, a) = K a := by
    intro a
    have h1 := H a
    have h0 := H 0
    rw [hd] at h1 h0
    have split : G' (v, a) = G' (v, 0) + G' (0, a) := by rw [← map_add]; simp
    rw [map_zero, zero_add] at h0
    rw [split, show G' (v, 0) = dx L (x, v) + f by rw [← h0]; abel] at h1
    have := congrArg (fun z => z - f) h1
    simp at this
    rw [← this]; abel
  have hp : HasFDerivAt (fun w : E => (x, w)) (ContinuousLinearMap.inr ℝ E E) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hw := HasFDerivAt.comp v hG.hasFDerivAt hp
  have : fderiv ℝ (fun w => dv L (x, w)) v = G'.comp (ContinuousLinearMap.inr ℝ E E) := hw.fderiv
  rw [this]
  ext a
  simp [key]

end ExplainerForce

#print axioms ExplainerForce.kinetic_not_contDiff
#print axioms ExplainerForce.work_term_affine_relativistic
#print axioms ExplainerForce.accel_coeff_at
