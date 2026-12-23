/- Written for the Explainer page on energy and radiation; not part of release v1. The statements were written
   by an independent model from the page's sentences. Shown here: the only non-runaway solution of the Abraham-Lorentz-Dirac equation for a pulse accelerates before the pulse. -/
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

lemma tail_zero {m q T : ℝ} (hm : 0 < m) (hq : q ≠ 0) {f w : ℝ → ℝ} (hT : 0 < T) (hf : pulse T f)
    (hw : pulseSolution m q T f w) (hn : ¬ runsAway w) : ∀ s, T ≤ s → w s = 0 := by
  have hτ := tau_pos hm hq
  have hc : Continuous (fun t => w t * Real.exp (-t / tau0 m q)) := hw.1.mul (by fun_prop)
  have key : ∀ s, T < s → w s * Real.exp (-s / tau0 m q) = w T * Real.exp (-T / tau0 m q) := fun s hs => by
    refine (seg_eq (g' := fun x => -(f x / (m * tau0 m q)) * Real.exp (-x / tau0 m q)) hs hc ?_ ?_).symm
    · intro x hx
      obtain ⟨b, hb, he⟩ := hw.2 x (by linarith [hx.1]) (by linarith [hx.1])
      exact g_deriv hτ.ne' hm.ne' hb he
    · intro x hx; simp [hf.2.2 x hx.1]
  have hT0 : w T = 0 := by
    by_contra h
    apply hn
    have h1 := S1c_aux hm hq (A := w T * Real.exp (-T / tau0 m q)) (mul_ne_zero h (Real.exp_pos _).ne')
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop T] with s hs
    unfold freeW
    rw [← key s hs, mul_assoc, ← Real.exp_add]
    have : -s / tau0 m q + s / tau0 m q = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  intro s hs
  rcases hs.eq_or_lt with h | h
  · rw [← h]; exact hT0
  · have := key s h
    rw [hT0, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_right (Real.exp_pos _).ne'

theorem S1d_proved (m q T : ℝ) (hm : 0 < m) (hq : q ≠ 0) (hT : 0 < T)
    (f : ℝ → ℝ) (hf : pulse T f) (w : ℝ → ℝ)
    (hw : pulseSolution m q T f w) (hn : ¬ runsAway w) :
    (∀ s, s < 0 → 0 < w s) ∧
    (∀ v, pulseSolution m q T f v → ¬ runsAway v → v = w) := by
  have hτ := tau_pos hm hq
  have hτ' := hτ.ne'
  constructor
  · have hc : Continuous (fun t => w t * Real.exp (-t / tau0 m q)) := hw.1.mul (by fun_prop)
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun t => w t * Real.exp (-t / tau0 m q))
      (fun x => -(f x / (m * tau0 m q)) * Real.exp (-x / tau0 m q)) hT hc.continuousOn (fun x hx => by
        obtain ⟨b, hb, he⟩ := hw.2 x hx.1.ne' hx.2.ne
        exact g_deriv hτ' hm.ne' hb he)
    have hwT := tail_zero hm hq hT hf hw hn T le_rfl
    have hfc := hf.2.1 c hc1.1 hc1.2
    have hneg : -(f c / (m * tau0 m q)) * Real.exp (-c / tau0 m q) < 0 := by
      have : 0 < f c / (m * tau0 m q) * Real.exp (-c / tau0 m q) := by positivity
      linarith
    have hw0 : 0 < w 0 := by
      rw [hc2] at hneg
      simp only [hwT, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero, zero_sub] at hneg
      by_contra h
      have : 0 ≤ -w 0 / T := div_nonneg (by linarith) hT.le
      linarith
    intro s hs
    have h0 := seg_eq (g' := fun x => -(f x / (m * tau0 m q)) * Real.exp (-x / tau0 m q)) hs hc
      (fun x hx => by
        obtain ⟨b, hb, he⟩ := hw.2 x hx.2.ne (by linarith [hx.2])
        exact g_deriv hτ' hm.ne' hb he) (fun x hx => by simp [hf.1 x hx.2])
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one] at h0
    by_contra h
    have : w s * Real.exp (-s / tau0 m q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  · intro v hv hnv
    have hc : Continuous (fun t => (v t - w t) * Real.exp (-t / tau0 m q)) :=
      (hv.1.sub hw.1).mul (by fun_prop)
    have hd : ∀ x, x ≠ 0 → x ≠ T →
        HasDerivAt (fun t => (v t - w t) * Real.exp (-t / tau0 m q)) 0 x := fun x h0 h1 => by
      obtain ⟨b, hb, he⟩ := hv.2 x h0 h1
      obtain ⟨b', hb', he'⟩ := hw.2 x h0 h1
      have := g_deriv hτ' hm.ne' (f := fun _ => 0) (hb.sub hb')
        (by simp only [Pi.sub_apply]; linear_combination he - he')
      simpa using this
    have hvT := tail_zero hm hq hT hf hv hnv
    have hwT := tail_zero hm hq hT hf hw hn
    have done : ∀ s, (v s - w s) * Real.exp (-s / tau0 m q) = 0 → v s = w s := fun s h => by
      have := (mul_eq_zero.mp h).resolve_right (Real.exp_pos _).ne'
      linarith
    have mid : ∀ s, 0 ≤ s → s < T → (v s - w s) * Real.exp (-s / tau0 m q) = 0 := fun s h0 h1 => by
      have := seg_eq (g' := fun _ => 0) h1 hc
        (fun x hx => hd x (by linarith [hx.1] : (0:ℝ) < x).ne' hx.2.ne) (fun _ _ => rfl)
      rw [this, hvT T le_rfl, hwT T le_rfl]; simp
    funext s
    rcases lt_or_ge s 0 with h | h
    · apply done
      have := seg_eq (g' := fun _ => 0) h hc
        (fun x hx => hd x hx.2.ne (by linarith [hx.2])) (fun _ _ => rfl)
      rw [this]; exact mid 0 le_rfl hT
    · rcases lt_or_ge s T with h1 | h1
      · exact done s (mid s h h1)
      · rw [hvT s h1, hwT s h1]

#print axioms S1d_proved
end glue

end

end RT

#print axioms RT.S1d_proved
