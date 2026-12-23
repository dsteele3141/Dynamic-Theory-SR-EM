/- Written for the Explainer page on Maxwell's equations; not part of release v1. The theorems were stated by
   an independent model from the page's sentences and are proved here from release v1 (Layer2/Lean/SevenToFourMaxwell.lean).
   S2a: the five source equations in vector form. S2b: if the FIELDS do not depend on the mass coordinate, the
   selected equations are exactly Maxwell's four. -/
import Layer2.Lean.SevenToFourMaxwell
import Layer2.Lean.RelativisticLorentzUniqueness
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Physlib.SpaceAndTime.SpaceTime.Derivatives


open SpaceTime
namespace RT
noncomputable section

abbrev Ix (d : ℕ) := Fin 1 ⊕ Fin d
abbrev TwoField (d : ℕ) := Ix d → Ix d → SpaceTime d → ℝ
abbrev Point := SpaceTime 4
abbrev Field := Point → ℝ
abbrev Triple := Fin 3 → Field

def pd {d : ℕ} (j : Ix d) (f : SpaceTime d → ℝ) : SpaceTime d → ℝ :=
  ∂_ j f

def fieldStrength (A : Ix 4 → Field) (j k : Ix 4) : Field :=
  pd j (A k) - pd k (A j)

def skew {d : ℕ} (F : TwoField d) : Prop :=
  ∀ j k, F j k = -F k j

def tIx : Ix 4 := Sum.inl 0
def sp (a : Fin 3) : Ix 4 := Sum.inr a.castSucc
def mIx : Ix 4 := Sum.inr 3

-- The real coordinates are ct and γ / a₀.
def dt (c : ℝ) (f : Field) (p : Point) : ℝ := c * pd tIx f p
def dGamma (a₀ : ℝ) (f : Field) (p : Point) : ℝ := (1 / a₀) * pd mIx f p

-- Pulling back a covariant time slot multiplies it by i.
def electric (F : TwoField 4) (a : Fin 3) : Field := -F tIx (sp a)
def magnetic (F : TwoField 4) (a : Fin 3) : Field :=
  F (sp (a + 1)) (sp (a + 2))
def mixed (F : TwoField 4) (a : Fin 3) : Field := F (sp a) mIx
def vZero (F : TwoField 4) : Field := -F tIx mIx

def div3 (W : Triple) (p : Point) : ℝ :=
  ∑ a : Fin 3, pd (sp a) (W a) p

def curl3 (W : Triple) (a : Fin 3) (p : Point) : ℝ :=
  pd (sp (a + 1)) (W (a + 2)) p - pd (sp (a + 2)) (W (a + 1)) p

def cyclicSum (F : TwoField 4) (i j k : Ix 4) (p : Point) : ℝ :=
  pd i (F j k) p + pd j (F k i) p + pd k (F i j) p

def faradayLHS (c : ℝ) (E B : Triple) (a : Fin 3) (p : Point) : ℝ :=
  curl3 E a p + (1 / c) * dt c (B a) p

-- Record both the component expansion and the identity it gives.
def vanishesAs (s r : ℝ) : Prop := s = r ∧ r = 0


-- g gives the constant diagonal entries of the inverse metric.
def contraction {d : ℕ} (g : Ix d → ℝ) (F : TwoField d) (j : Ix d)
    (p : SpaceTime d) : ℝ :=
  ∑ k : Ix d, g k * pd k (F j k) p

def metric : Ix 4 → ℝ
  | Sum.inl _ => -1
  | Sum.inr _ => 1

def current (c : ℝ) (ρ : Field) (J : Triple) (J₄ : Field) : Ix 4 → Field
  | Sum.inl _ => fun p => -c * ρ p
  | Sum.inr k => if h : k.val < 3 then J ⟨k.val, h⟩ else J₄

def sourceAt (c : ℝ) (F : TwoField 4) (K : Ix 4 → Field) (j : Ix 4)
    (p : Point) : Prop :=
  contraction metric F j p = (4 * Real.pi / c) * K j p

def ampereLHS (c : ℝ) (E B : Triple) (a : Fin 3) (p : Point) : ℝ :=
  curl3 B a p - (1 / c) * dt c (E a) p


-- Linear functionals annihilating the fifth direction detect exactly
-- the other four coordinates. This tests constancy along whole lines.
def gammaIndependent (f : Field) : Prop :=
  ∀ p q : Point, (∀ L : Point →L[ℝ] ℝ, pd mIx L = 0 → L p = L q) → f p = f q

def gauss (E : Triple) (ρ : Field) (p : Point) : Prop :=
  div3 E p = 4 * Real.pi * ρ p

def ampereMaxwell (c : ℝ) (E B J : Triple) (a : Fin 3) (p : Point) : Prop :=
  ampereLHS c E B a p = (4 * Real.pi / c) * J a p

def maxwell (c : ℝ) (E B : Triple) (ρ : Field) (J : Triple) (p : Point) : Prop :=
  gauss E ρ p ∧ (∀ a, ampereMaxwell c E B J a p) ∧
  div3 B p = 0 ∧ (∀ a, faradayLHS c E B a p = 0)



def currentDiv (K : Ix 4 → Field) (p : Point) : ℝ :=
  ∑ j : Ix 4, metric j * pd j (K j) p

def sources (c : ℝ) (F : TwoField 4) (ρ : Field) (J : Triple) (J₄ : Field) : Prop :=
  ∀ j p, sourceAt c F (current c ρ J J₄) j p




/-! ### Glue: blind statements from the released theorems (`DTWilliams.SevenToFourMaxwell`), and back -/
section glue

lemma pd_neg {d : ℕ} (j : Ix d) (f : SpaceTime d → ℝ) (p : SpaceTime d) :
    pd j (-f) p = -pd j f p :=
  congrFun (DTWilliams.SevenToFourMaxwell.deriv_neg' j f) p

lemma pd_skew {d : ℕ} {F : TwoField d} (hF : skew F) (l j k : Ix d) (p : SpaceTime d) :
    pd l (F j k) p = -pd l (F k j) p := by
  rw [hF j k, pd_neg]

lemma skew_fs (A : Ix 4 → Field) : skew (fieldStrength A) := by
  intro j k; simp [fieldStrength]

lemma pd_diag {d : ℕ} {F : TwoField d} (hF : skew F) (l j : Ix d) (p : SpaceTime d) :
    pd l (F j j) p = 0 := by
  have := pd_skew hF l j j p; linarith

lemma dtc {c : ℝ} (hc : c ≠ 0) (f : Field) (p : Point) : (1 / c) * dt c f p = pd tIx f p := by
  unfold dt; field_simp

lemma dga {a : ℝ} (ha : a ≠ 0) (f : Field) (p : Point) : a * dGamma a f p = pd mIx f p := by
  unfold dGamma; field_simp

lemma contr (F : TwoField 4) (j : Ix 4) (p : Point) :
    contraction metric F j p = -pd tIx (F j tIx) p +
      (pd (sp 0) (F j (sp 0)) p + pd (sp 1) (F j (sp 1)) p + pd (sp 2) (F j (sp 2)) p)
      + pd mIx (F j mIx) p := by
  unfold contraction
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_castSucc (n := 3), Fin.sum_univ_three]
  show -1 * pd tIx (F j tIx) p + (1 * pd (sp 0) (F j (sp 0)) p + 1 * pd (sp 1) (F j (sp 1)) p
    + 1 * pd (sp 2) (F j (sp 2)) p + 1 * pd mIx (F j mIx) p) = _
  ring

lemma cur_sp (c : ℝ) (ρ : Field) (J : Triple) (J₄ : Field) (a : Fin 3) :
    current c ρ J J₄ (sp a) = J a := by simp [current, sp]

lemma cur_m (c : ℝ) (ρ : Field) (J : Triple) (J₄ : Field) :
    current c ρ J J₄ mIx = J₄ := by simp [current, mIx]

theorem S2a_proved (c a₀ : ℝ) (hc : c ≠ 0) (ha : a₀ ≠ 0)
    (F : TwoField 4) (hF : skew F) (ρ : Field) (J : Triple) (J₄ : Field)
    (p : Point) :
    let src := sourceAt c F (current c ρ J J₄)
    let E := electric F
    let B := magnetic F
    let V := mixed F
    (src tIx p ↔ div3 E p + a₀ * dGamma a₀ (vZero F) p = 4 * Real.pi * ρ p) ∧
    (∀ a, src (sp a) p ↔ ampereLHS c E B a p + a₀ * dGamma a₀ (V a) p =
      (4 * Real.pi / c) * J a p) ∧
    (src mIx p ↔ div3 V p + (1 / c) * dt c (vZero F) p =
      -(4 * Real.pi / c) * J₄ p) := by
  intro src E B V
  refine ⟨?_, fun a => ?_, ?_⟩
  · show contraction metric F tIx p = (4 * Real.pi / c) * (-c * ρ p) ↔ _
    rw [contr, dga ha, div3, Fin.sum_univ_three, pd_diag hF]
    show _ ↔ pd (sp 0) (-F tIx (sp 0)) p + pd (sp 1) (-F tIx (sp 1)) p + pd (sp 2) (-F tIx (sp 2)) p
      + pd mIx (-F tIx mIx) p = _
    simp only [pd_neg]
    have : (4 * Real.pi / c) * (-c * ρ p) = -(4 * Real.pi * ρ p) := by field_simp
    rw [this]; constructor <;> intro h <;> linarith
  · show contraction metric F (sp a) p = (4 * Real.pi / c) * current c ρ J J₄ (sp a) p ↔ _
    rw [cur_sp, contr, dga ha, ampereLHS, dtc hc, curl3]
    have hE : pd tIx (E a) p = pd tIx (F (sp a) tIx) p := by
      show pd tIx (-F tIx (sp a)) p = _
      rw [pd_neg, pd_skew hF tIx (sp a) tIx]
    rw [hE]
    have hV : pd mIx (V a) p = pd mIx (F (sp a) mIx) p := rfl
    rw [hV]
    have key : pd (sp 0) (F (sp a) (sp 0)) p + pd (sp 1) (F (sp a) (sp 1)) p + pd (sp 2) (F (sp a) (sp 2)) p
        = pd (sp (a+1)) (B (a+2)) p - pd (sp (a+2)) (B (a+1)) p := by
      fin_cases a
      · show pd (sp 0) (F (sp 0) (sp 0)) p + pd (sp 1) (F (sp 0) (sp 1)) p + pd (sp 2) (F (sp 0) (sp 2)) p
          = pd (sp 1) (F (sp 0) (sp 1)) p - pd (sp 2) (F (sp 2) (sp 0)) p
        rw [pd_diag hF, pd_skew hF (sp 2) (sp 0) (sp 2)]; ring
      · show pd (sp 0) (F (sp 1) (sp 0)) p + pd (sp 1) (F (sp 1) (sp 1)) p + pd (sp 2) (F (sp 1) (sp 2)) p
          = pd (sp 2) (F (sp 1) (sp 2)) p - pd (sp 0) (F (sp 0) (sp 1)) p
        rw [pd_diag hF, pd_skew hF (sp 0) (sp 1) (sp 0)]; ring
      · show pd (sp 0) (F (sp 2) (sp 0)) p + pd (sp 1) (F (sp 2) (sp 1)) p + pd (sp 2) (F (sp 2) (sp 2)) p
          = pd (sp 0) (F (sp 2) (sp 0)) p - pd (sp 1) (F (sp 1) (sp 2)) p
        rw [pd_diag hF, pd_skew hF (sp 1) (sp 2) (sp 1)]; ring
    rw [key]; constructor <;> intro h <;> linarith
  · show contraction metric F mIx p = (4 * Real.pi / c) * current c ρ J J₄ mIx p ↔ _
    rw [cur_m, contr, dtc hc, div3, Fin.sum_univ_three, pd_diag hF]
    show _ ↔ pd (sp 0) (F (sp 0) mIx) p + pd (sp 1) (F (sp 1) mIx) p + pd (sp 2) (F (sp 2) mIx) p
      + pd tIx (-F tIx mIx) p = _
    rw [pd_neg, pd_skew hF tIx mIx tIx, pd_skew hF (sp 0) mIx, pd_skew hF (sp 1) mIx, pd_skew hF (sp 2) mIx]
    constructor <;> intro h <;> linarith

lemma pd_clm (L : Point →L[ℝ] ℝ) (x : Point) :
    pd mIx (fun y => L y) x = L (Lorentz.Vector.basis mIx) := by
  show fderiv ℝ (fun y => L y) x _ = _
  rw [show (fun y => L y) = ⇑L from rfl, ContinuousLinearMap.fderiv]

/-- Constancy along the mass axis makes the mass derivative vanish (no regularity needed). -/
lemma pd_of_ind {f : Field} (h : gammaIndependent f) (p : Point) : pd mIx f p = 0 := by
  by_cases hd : DifferentiableAt ℝ f p
  · have h1 : HasLineDerivAt ℝ f (fderiv ℝ f p (Lorentz.Vector.basis mIx)) p (Lorentz.Vector.basis mIx) :=
      hd.hasFDerivAt.hasLineDerivAt _
    have h2 : (fun t : ℝ => f (p + t • (Lorentz.Vector.basis mIx : Point))) = fun _ => f p := by
      funext t
      refine (h p _ fun L hL => ?_).symm
      have : L (Lorentz.Vector.basis mIx) = 0 := by
        rw [← pd_clm L p]; exact congrFun hL p
      rw [map_add, map_smul, this, smul_zero, add_zero]
    have h3 : HasDerivAt (fun t : ℝ => f (p + t • (Lorentz.Vector.basis mIx : Point)))
        (fderiv ℝ f p (Lorentz.Vector.basis mIx)) 0 := h1
    rw [h2] at h3
    exact h3.unique (hasDerivAt_const _ _)
  · show fderiv ℝ f p _ = 0
    rw [fderiv_zero_of_not_differentiableAt hd]; rfl

/-- The converse, for a differentiable function. -/
lemma ind_of_pd {f : Field} (hf : Differentiable ℝ f) (h : ∀ p, pd mIx f p = 0) :
    gammaIndependent f := by
  intro p q hpq
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (p + s • (q - p))) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => p + s • (q - p)) (q - p) s := by
      simpa using ((hasDerivAt_id s).smul_const (q - p)).const_add p
    have h2 := (hf (p + s • (q - p))).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : fderiv ℝ f (p + s • (q - p)) (q - p) = 0 := by
      have := hpq (fderiv ℝ f (p + s • (q - p))) (by
        funext x
        exact (pd_clm _ x).trans (h _))
      rw [map_sub, this, sub_self]
    rw [h3] at h2; exact h2
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 0 1
  simpa using this

theorem S2b_proved (c : ℝ) (hc : c ≠ 0) (F : TwoField 4) (hF : skew F)
    (hind : ∀ j k, gammaIndependent (F j k))
    (ρ : Field) (J : Triple) (J₄ : Field) (p : Point) :
    let src := sourceAt c F (current c ρ J J₄)
    let E := electric F
    let B := magnetic F
    (src tIx p ↔ gauss E ρ p) ∧
    (∀ a, src (sp a) p ↔ ampereMaxwell c E B J a p) ∧
    ((src tIx p ∧ (∀ a, src (sp a) p) ∧
      cyclicSum F (sp 0) (sp 1) (sp 2) p = 0 ∧
      (∀ a : Fin 3, cyclicSum F tIx (sp (a + 1)) (sp (a + 2)) p = 0)) ↔
      maxwell c E B ρ J p) := by
  intro src E B
  obtain ⟨h1, h2, -⟩ := S2a_proved c 1 hc one_ne_zero F hF ρ J J₄ p
  have g1 : src tIx p ↔ gauss E ρ p := by
    refine h1.trans ?_
    rw [dga one_ne_zero]
    have : pd mIx (vZero F) p = 0 := by
      show pd mIx (-F tIx mIx) p = 0
      rw [pd_neg, pd_of_ind (hind _ _), neg_zero]
    rw [this, add_zero]; rfl
  have g2 : ∀ a, src (sp a) p ↔ ampereMaxwell c E B J a p := by
    intro a
    refine (h2 a).trans ?_
    rw [dga one_ne_zero]
    have : pd mIx (mixed F a) p = 0 := pd_of_ind (hind _ _) p
    rw [this, add_zero]; rfl
  have g3 : cyclicSum F (sp 0) (sp 1) (sp 2) p = div3 B p := by
    rw [div3, Fin.sum_univ_three]; rfl
  have g4 : ∀ a : Fin 3, cyclicSum F tIx (sp (a+1)) (sp (a+2)) p = faradayLHS c E B a p := by
    intro a
    rw [faradayLHS, dtc hc, curl3]
    show pd tIx (F (sp (a+1)) (sp (a+2))) p + pd (sp (a+1)) (F (sp (a+2)) tIx) p
        + pd (sp (a+2)) (F tIx (sp (a+1))) p
      = pd (sp (a+1)) (-F tIx (sp (a+2))) p - pd (sp (a+2)) (-F tIx (sp (a+1))) p
        + pd tIx (F (sp (a+1)) (sp (a+2))) p
    rw [pd_neg, pd_neg, pd_skew hF (sp (a+1)) (sp (a+2)) tIx]; ring
  refine ⟨g1, g2, ?_⟩
  unfold maxwell
  rw [g1, g3]; simp only [g2, g4]

/-- The released `divergence_reduces` with the Minkowski weights, for the time and space components,
    from the blind S2b alone (hypothesis `H`). -/
theorem anchor_from_S2b
    (H : ∀ (F : TwoField 4), skew F → (∀ j k, gammaIndependent (F j k)) →
      ∀ (ρ : Field) (J : Triple) (J₄ : Field) (p : Point),
      (sourceAt 1 F (current 1 ρ J J₄) tIx p ↔ gauss (electric F) ρ p) ∧
      (∀ a, sourceAt 1 F (current 1 ρ J J₄) (sp a) p ↔
        ampereMaxwell 1 (electric F) (magnetic F) J a p))
    (A : Ix 4 → Field) (hA : ∀ j, ContDiff ℝ 2 (A j)) (h4 : ∀ j, ∂_ mIx (A j) = 0) (p : Point) :
    contraction metric (fieldStrength A) tIx p = -div3 (electric (fieldStrength A)) p ∧
    ∀ a, contraction metric (fieldStrength A) (sp a) p =
      ampereLHS 1 (electric (fieldStrength A)) (magnetic (fieldStrength A)) a p := by
  have hd : ∀ j k, Differentiable ℝ (fieldStrength A j k) := fun j k =>
    (differentiable_deriv j _ (hA k)).sub (differentiable_deriv k _ (hA j))
  have hi : ∀ j k, gammaIndependent (fieldStrength A j k) := fun j k =>
    ind_of_pd (hd j k) fun x =>
      congrFun (DTWilliams.SevenToFourMaxwell.deriv_mass_fieldStrength A hA h4 j k) x
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  constructor
  · have h := (H _ (skew_fs A) hi (fun x => -contraction metric (fieldStrength A) tIx x / (4 * Real.pi))
      0 0 p).1.mp (by
        show _ = (4 * Real.pi / 1) * (-1 * (-contraction metric (fieldStrength A) tIx p / (4 * Real.pi)))
        field_simp)
    have h' : div3 (electric (fieldStrength A)) p
      = 4 * Real.pi * (-contraction metric (fieldStrength A) tIx p / (4 * Real.pi)) := h
    rw [mul_div_cancel₀ _ hpi] at h'
    linarith
  · intro a
    have h := ((H _ (skew_fs A) hi 0
      (fun b x => contraction metric (fieldStrength A) (sp b) x / (4 * Real.pi)) 0 p).2 a).mp (by
        show _ = (4 * Real.pi / 1) * current 1 0 _ 0 (sp a) p
        rw [cur_sp]; field_simp)
    have h' : ampereLHS 1 (electric (fieldStrength A)) (magnetic (fieldStrength A)) a p
      = (4 * Real.pi / 1) * (contraction metric (fieldStrength A) (sp a) p / (4 * Real.pi)) := h
    rw [h']; field_simp

end glue

end
end RT

#print axioms RT.S2a_proved
#print axioms RT.S2b_proved
#print axioms RT.anchor_from_S2b
