/- Written for the Explainer page on energy and radiation; not part of release v1. The statements were written
   by an independent model from the page's sentences. Shown here: a force of the form f + tau0 G(x, u) that agrees with the Abraham-Lorentz-Dirac equation to first order is the Landau-Lifshitz force, in four dimensions. -/
import Layer2.Lean.CP5_RadiationReaction
import Layer2.Lean.RelativisticLorentzUniqueness
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic


namespace RT

noncomputable section

open Filter

-- Units with c = 1. Components are contravariant unless lowered.
abbrev Four := Fin 4 → ℝ

def lower (v : Four) (i : Fin 4) : ℝ :=
  if i = 0 then v i else -(v i)

def mink (v w : Four) : ℝ := ∑ i, v i * lower w i

def aldRhs (m τ : ℝ) (force u a j : Four) : Four :=
  force + (m * τ) • (j + mink a a • u)

/- S1 -/

def tau0 (m q : ℝ) : ℝ := 2 * q ^ 2 / (3 * m)

def lineU (r : ℝ) : Four :=
  ![(Real.exp r + Real.exp (-r)) / 2, (Real.exp r - Real.exp (-r)) / 2, 0, 0]

def lineN (r : ℝ) : Four :=
  ![(Real.exp r - Real.exp (-r)) / 2, (Real.exp r + Real.exp (-r)) / 2, 0, 0]

def scalarALDAt (m q : ℝ) (f w : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ b : ℝ, HasDerivAt w b s ∧ m * w s = f s + m * tau0 m q * b

-- Line motion along the first spatial axis, with signed proper force f.

def freeW (m q A s : ℝ) : ℝ := A * Real.exp (s / tau0 m q)


def runsAway (w : ℝ → ℝ) : Prop :=
  Tendsto (fun s => |w s|) atTop atTop


def pulse (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ s, s < 0 → f s = 0) ∧ (∀ s, 0 < s → s < T → 0 < f s) ∧
  (∀ s, T < s → f s = 0)

def pulseSolution (m q T : ℝ) (f w : ℝ → ℝ) : Prop :=
  Continuous w ∧ ∀ s, s ≠ 0 → s ≠ T → scalarALDAt m q f w s


-- Exact existence condition for the same solution convention.

/- S2 -/

abbrev Tensor := Fin 4 → Fin 4 → ℝ
abbrev Field := Four → Tensor
abbrev State := Four × Four

def smoothField (F : Field) : Prop := ∀ n : ℕ, ContDiff ℝ n F

def skewField (F : Field) : Prop :=
  ∀ x i j, F x i j = -(F x j i)

def act (B : Tensor) (u : Four) : Four :=
  fun i => ∑ j, B i j * lower u j

def totalForce (q τ : ℝ) (F : Field) (G : State → Four) (z : State) : Four :=
  q • act (F z.1) z.2 + τ • G z

def accel (m q τ : ℝ) (F : Field) (G : State → Four) (z : State) : Four :=
  m⁻¹ • totalForce q τ F G z

-- The state evolves with derivative (u, a). The same a enters both ALD terms.
def matchesALD (m q : ℝ) (F : Field) (G : State → Four) (z : State) : Prop :=
  ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ τ : ℝ, 0 < τ → τ < δ →
    let A := accel m q τ F G
    let a := A z
    let j := fderiv ℝ A z (z.2, a)
    DifferentiableAt ℝ A z ∧
      ‖m • a - aldRhs m τ (q • act (F z.1) z.2) z.2 a j‖ ≤ C * τ ^ 2

def correction (m q : ℝ) (F : Field) (z : State) : Four :=
  let v := act (F z.1) z.2
  q • act (fderiv ℝ F z.1 z.2) z.2 +
    (q ^ 2 / m) • act (F z.1) v +
    (q ^ 2 / m * mink v v) • z.2



-- Allow the mass in p = M u to vary before imposing the force law.


/-! ### Proofs of the blind statements, and the released theorems (`DTWilliams.RadiationReaction`) from them -/
section glue

lemma seg_eq {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Continuous g)
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) (h0 : ∀ x ∈ Set.Ioo a b, g' x = 0) : g a = g b := by
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope g g' hab hc.continuousOn hd
  rw [h0 c hc1, eq_comm, div_eq_zero_iff] at hc2
  rcases hc2 with h | h <;> linarith

lemma tau_pos {m q : ℝ} (hm : 0 < m) (hq : q ≠ 0) : 0 < tau0 m q := by
  unfold tau0; positivity

lemma g_deriv {m τ : ℝ} (hτ : τ ≠ 0) (hm : m ≠ 0) {f w : ℝ → ℝ} {s b : ℝ} (hw : HasDerivAt w b s)
    (he : m * w s = f s + m * τ * b) :
    HasDerivAt (fun t => w t * Real.exp (-t / τ)) (-(f s / (m * τ)) * Real.exp (-s / τ)) s := by
  have h1 : HasDerivAt (fun t : ℝ => -t / τ) (-1 / τ) s := (hasDerivAt_id' s).neg.div_const τ
  have h := hw.mul h1.exp
  have hb : b = (m * w s - f s) / (m * τ) := by field_simp; linarith
  convert h using 1
  rw [hb]; field_simp; ring

lemma S1c_aux {m q A : ℝ} (hm : 0 < m) (hq : q ≠ 0) (hA : A ≠ 0) : runsAway (freeW m q A) := by
  have h := DTWilliams.RadiationReaction.runaway_unbounded (abs_pos.mpr hA) (tau_pos hm hq)
  unfold runsAway
  refine h.congr fun s => ?_
  rw [freeW, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma mink4 (v w : Four) : mink v w = v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3 := by
  simp [mink, lower, Fin.sum_univ_four]; ring

lemma act4 (B : Tensor) (u : Four) (i : Fin 4) :
    act B u i = B i 0 * u 0 - B i 1 * u 1 - B i 2 * u 2 - B i 3 * u 3 := by
  simp [act, lower, Fin.sum_univ_four]; ring

lemma mink_cont : Continuous fun v : Four => mink v v := by
  simp only [mink4]; fun_prop

lemma act_deriv (F : Field) (hF : smoothField F) (x u b : Four) :
    HasFDerivAt (fun z : State => act (F z.1) z.2)
      (fderiv ℝ (fun z : State => act (F z.1) z.2) (x, u)) (x, u) ∧
    fderiv ℝ (fun z : State => act (F z.1) z.2) (x, u) (u, b) = act (fderiv ℝ F x u) u + act (F x) b := by
  have hFx : HasFDerivAt F (fderiv ℝ F x) x :=
    ((hF 1).differentiable (by norm_num) x).hasFDerivAt
  have h1 : HasFDerivAt (fun z : State => F z.1) ((fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ Four Four)) (x, u) :=
    HasFDerivAt.comp (x, u) (f := Prod.fst) hFx hasFDerivAt_fst
  have hB : ∀ i j, HasFDerivAt (fun z : State => F z.1 i j)
      ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) i).comp
        ((fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ Four Four)))) (x, u) := fun i j =>
    hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h1 i) j
  have hu : ∀ j, HasFDerivAt (fun z : State => z.2 j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).comp (ContinuousLinearMap.snd ℝ Four Four)) (x, u) :=
    fun j => hasFDerivAt_pi'.1 (hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, u) : State))) j
  have hcomp : ∀ i, HasFDerivAt (fun z : State => act (F z.1) z.2 i) _ (x, u) := fun i => by
    have := ((((hB i 0).mul (hu 0)).sub ((hB i 1).mul (hu 1))).sub ((hB i 2).mul (hu 2))).sub ((hB i 3).mul (hu 3))
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp only [act4, Pi.sub_apply, Pi.mul_apply])
  have hall := hasFDerivAt_pi.2 hcomp
  refine ⟨hall.differentiableAt.hasFDerivAt, ?_⟩
  rw [HasFDerivAt.fderiv (f := fun z : State => act (F z.1) z.2) hall]
  funext i
  simp only [ContinuousLinearMap.coe_pi', Pi.add_apply, act4]
  simp
  ring

theorem S2a_proved (m q : ℝ) (hm : m ≠ 0) (F : Field) (hF : smoothField F)
    (G : State → Four) (x u : Four) (h : matchesALD m q F G (x, u)) :
    G (x, u) = correction m q F (x, u) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := h
  set Φ : State → Four := fun z => act (F z.1) z.2 with hΦ
  have hΦd := (act_deriv F hF x u 0).1
  have hGd : DifferentiableAt ℝ G (x, u) := by
    have h1 := (h (δ / 2) (by positivity) (by linarith)).1
    have h2 : DifferentiableAt ℝ (fun z => (δ / 2)⁻¹ • (m • accel m q (δ / 2) F G z - q • Φ z)) (x, u) := by
      have h3 := ((h1.const_smul m).sub (hΦd.differentiableAt.const_smul q)).const_smul (δ / 2)⁻¹
      exact h3
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    have hd : δ / 2 ≠ 0 := by positivity
    simp only [accel, totalForce, smul_smul, mul_inv_cancel₀ hm, one_smul, hΦ, add_sub_cancel_left,
      inv_mul_cancel₀ hd]
  set a : ℝ → Four := fun τ => m⁻¹ • (q • Φ (x, u) + τ • G (x, u)) with ha
  have hj : ∀ τ, fderiv ℝ (accel m q τ F G) (x, u) =
      m⁻¹ • (q • fderiv ℝ Φ (x, u) + τ • fderiv ℝ G (x, u)) := fun τ =>
    (((hΦd.const_smul q).add (hGd.hasFDerivAt.const_smul τ)).const_smul m⁻¹).fderiv
  set H : ℝ → Four := fun τ => G (x, u) - (q • fderiv ℝ Φ (x, u) (u, a τ) + τ • fderiv ℝ G (x, u) (u, a τ))
      - (m * mink (a τ) (a τ)) • u with hH
  have hac : Continuous a := by fun_prop
  have hHc : Continuous H := by
    have h1 : Continuous fun τ => mink (a τ) (a τ) := mink_cont.comp hac
    have h2 : Continuous fun τ => fderiv ℝ Φ (x, u) (u, a τ) :=
      (fderiv ℝ Φ (x, u)).continuous.comp (continuous_const.prodMk hac)
    have h3 : Continuous fun τ => fderiv ℝ G (x, u) (u, a τ) :=
      (fderiv ℝ G (x, u)).continuous.comp (continuous_const.prodMk hac)
    fun_prop
  have hb : ∀ τ, 0 < τ → τ < δ → ‖H τ‖ ≤ C * τ := fun τ h0 h1 => by
    have h2 := (h τ h0 h1).2
    have e : m • accel m q τ F G (x, u) - aldRhs m τ (q • act (F x) u) u (accel m q τ F G (x, u))
        (fderiv ℝ (accel m q τ F G) (x, u) (u, accel m q τ F G (x, u))) = τ • H τ := by
      have e1 : accel m q τ F G (x, u) = a τ := rfl
      rw [e1, hj τ]
      have e2 : m • a τ = q • Φ (x, u) + τ • G (x, u) := by
        simp only [ha, smul_smul, mul_inv_cancel₀ hm, one_smul]
      rw [e2]
      funext i
      simp only [aldRhs, hH, hΦ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply]
      field_simp
      ring
    have h3 : ‖τ • H τ‖ ≤ C * τ ^ 2 := by rw [← e]; exact h2
    rw [norm_smul, Real.norm_of_nonneg h0.le] at h3
    have : τ * ‖H τ‖ ≤ τ * (C * τ) := by linarith [h3, (by ring : C * τ ^ 2 = τ * (C * τ))]
    exact le_of_mul_le_mul_left this h0
  have hH0 : H 0 = 0 := by
    rw [← norm_le_zero_iff]
    have l1 : Tendsto (fun τ => ‖H τ‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖H 0‖) :=
      (hHc.norm.tendsto 0).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun τ : ℝ => C * τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have : Tendsto (fun τ : ℝ => C * τ) (nhds 0) (nhds (C * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with τ hτ using hb τ hτ.1 hτ.2
  have ha0 : a 0 = (q / m) • act (F x) u := by
    simp only [ha, hΦ, zero_smul, add_zero, smul_smul]; congr 1; field_simp
  have hE : G (x, u) = q • fderiv ℝ Φ (x, u) (u, a 0) + (m * mink (a 0) (a 0)) • u := by
    have := hH0
    simp only [hH, zero_smul, add_zero] at this
    rw [sub_sub, sub_eq_zero] at this; exact this
  rw [hE, (act_deriv F hF x u (a 0)).2, ha0]
  funext i
  simp only [correction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, act4, mink4]
  field_simp

lemma fderiv_skew (F : Field) (hF : smoothField F) (hsk : skewField F) (x u : Four) (i j : Fin 4) :
    fderiv ℝ F x u i j = -(fderiv ℝ F x u j i) := by
  have hFx : HasFDerivAt F (fderiv ℝ F x) x := ((hF 1).differentiable (by norm_num) x).hasFDerivAt
  have h1 := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hFx i) j
  have h2 := (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hFx j) i).neg
  have h3 : (fun y => F y i j) = -(fun y => F y j i) := funext fun y => hsk y i j
  rw [h3] at h1
  have := congrArg (fun L => L u) (h1.unique h2)
  simpa using this

theorem S2b_proved (m q : ℝ) (F : Field) (hF : smoothField F) (hsk : skewField F)
    (x u : Four) (hu : mink u u = 1) :
    mink (correction m q F (x, u)) u = 0 := by
  have hD := fderiv_skew F hF hsk x u
  have quad : ∀ B : Tensor, (∀ i j, B i j = -(B j i)) → ∀ v w : Four, mink (act B v) w = -mink v (act B w) := by
    intro B hB v w
    simp only [mink4, act4]
    have d0 := hB 0 0; have d1 := hB 1 1; have d2 := hB 2 2; have d3 := hB 3 3
    have e0 : B 0 0 = 0 := by linarith
    have e1 : B 1 1 = 0 := by linarith
    have e2 : B 2 2 = 0 := by linarith
    have e3 : B 3 3 = 0 := by linarith
    rw [e0, e1, e2, e3, hB 1 0, hB 2 0, hB 3 0, hB 2 1, hB 3 1, hB 3 2]
    ring
  have symm : ∀ v w : Four, mink v w = mink w v := fun v w => by simp only [mink4]; ring
  have add : ∀ a b v : Four, mink (a + b) v = mink a v + mink b v := fun a b v => by
    simp only [mink4, Pi.add_apply]; ring
  have sm : ∀ (c : ℝ) (a v : Four), mink (c • a) v = c * mink a v := fun c a v => by
    simp only [mink4, Pi.smul_apply, smul_eq_mul]; ring
  have t1 : mink (act (fderiv ℝ F x u) u) u = 0 := by
    have := quad _ hD u u
    rw [symm u] at this; linarith
  have t2 := quad _ (hsk x) (act (F x) u) u
  simp only [correction, add, sm, t1, t2, hu]
  ring

theorem S2d_proved (m q : ℝ) (F : Field) (x u : Four)
    (hzero : F x = 0) (hdzero : fderiv ℝ F x = 0) :
    correction m q F (x, u) = 0 := by
  funext i
  simp [correction, act4, mink4, hzero, hdzero]

#print axioms S2a_proved
#print axioms S2b_proved
#print axioms S2d_proved
end glue

end

end RT

#print axioms RT.S2a_proved
#print axioms RT.S2b_proved
#print axioms RT.S2d_proved
