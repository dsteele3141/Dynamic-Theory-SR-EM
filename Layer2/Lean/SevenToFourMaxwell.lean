/-
  From the 5D field equations to Maxwell's four (E2 of the SR-EM project),
  over Physlib's space-time and its coordinate derivatives.

  Supplementary Materials (SR-EM): step [E2], Sec. S3 (code index: Sec. S8).

  Source: P. E. Williams, LA-8370-MS (LASL, 1980), eqs (68)-(70) (the field
  equations in x0 = ict, x4 = γ/a0) and the "seven equations" read off them.
  Sage companion: `Layer2/Sage/seven_to_four_maxwell.sage`.

  Purpose. Physlib's `SpaceTime d` is (1+d)-dimensional Minkowski space with
  coordinate derivatives `∂_ μ`; at d = 4 it is DT's space-time-mass manifold
  (index `Fin 1 ⊕ Fin 4`, mass axis `Sum.inr (Fin.last 3)`). For a potential
  A_μ of class C² (C³ where third derivatives appear), with F_μν = ∂_μ A_ν − ∂_ν A_μ:

  (1) BIANCHI: ∂_λ F_μν + ∂_μ F_νλ + ∂_ν F_λμ = 0, in any dimension. In 5D
      its 10 components are 4 space-time ones (div B, Faraday) and 6 with a
      mass index (the V-field equations [f], [g] of the Sage script).
  (2) CHARGE CONSERVATION: for ANY antisymmetric C² field and any diagonal
      metric weights c_μ, Σ_μν c_μ c_ν ∂_μ ∂_ν F_μν = 0. So the current defined
      by the source equations is conserved, including its mass component J⁴
      (equation [e] follows from antisymmetry alone).
  (3) REDUCTION: if the potential does not depend on the mass coordinate
      (∂_4 A = 0), then
        (a) the 5D divergence Σ_ν c_ν ∂_ν F_μν is the 4D divergence: the term
            ∂_4 F_μ4, which carries the V-field into Maxwell's source equations
            (the a0 ∂V/∂γ terms of [c], [d]), drops out;
        (b) the Bianchi components with one mass index lose ∂_4 F_ab and involve
            V = F_a4 only (curl V = 0, the a0 ∂B/∂γ term of [f] drops out).
      So the V-sector decouples and the space-time equations are exactly
      Maxwell's four (two from Bianchi, two from the sources).
  (4) COUNTING: C(5,3) = C(4,3) + C(4,2) (10 = 4 + 6 Bianchi components) and
      5 = 4 + 1 source components.

  Convention. The real coordinates of Physlib are used; the Report's x0 = ict
  differs only by constant factors on ∂_0, which the arbitrary weights c_μ in
  (2)-(3) absorb. Only the commuting of partial derivatives (Clairaut, Physlib's
  `deriv_commute`) and linearity are used: no field equation is assumed.
-/

import Physlib.SpaceAndTime.SpaceTime.Derivatives

namespace DTWilliams.SevenToFourMaxwell

open SpaceTime

variable {d : ℕ}

/-- ∂ of a difference. -/
lemma deriv_sub' (μ : Fin 1 ⊕ Fin d) (f g : SpaceTime d → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∂_ μ (f - g) = ∂_ μ f - ∂_ μ g := by
  ext x
  simp [SpaceTime.deriv_eq, fderiv_sub (hf x) (hg x)]

/-- ∂ of a negative. -/
lemma deriv_neg' (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → ℝ) :
    ∂_ μ (-f) = -∂_ μ f := by
  ext x
  simp [SpaceTime.deriv_eq, fderiv_neg]

/-- The field strength F_μν = ∂_μ A_ν − ∂_ν A_μ (lower indices). -/
noncomputable def fieldStrength (A : Fin 1 ⊕ Fin d → SpaceTime d → ℝ)
    (μ ν : Fin 1 ⊕ Fin d) : SpaceTime d → ℝ :=
  ∂_ μ (A ν) - ∂_ ν (A μ)

lemma fieldStrength_antisymm (A : Fin 1 ⊕ Fin d → SpaceTime d → ℝ) (μ ν : Fin 1 ⊕ Fin d) :
    fieldStrength A ν μ = -fieldStrength A μ ν := by
  simp [fieldStrength]

/-- ∂_λ F_μν = ∂_λ∂_μ A_ν − ∂_λ∂_ν A_μ. -/
lemma deriv_fieldStrength (A : Fin 1 ⊕ Fin d → SpaceTime d → ℝ)
    (hA : ∀ ν, ContDiff ℝ 2 (A ν)) (l μ ν : Fin 1 ⊕ Fin d) :
    ∂_ l (fieldStrength A μ ν) = ∂_ l (∂_ μ (A ν)) - ∂_ l (∂_ ν (A μ)) :=
  deriv_sub' l _ _ (differentiable_deriv μ _ (hA ν)) (differentiable_deriv ν _ (hA μ))

/-- **(1) The Bianchi identity** ∂_λ F_μν + ∂_μ F_νλ + ∂_ν F_λμ = 0. -/
theorem bianchi (A : Fin 1 ⊕ Fin d → SpaceTime d → ℝ)
    (hA : ∀ ν, ContDiff ℝ 2 (A ν)) (l μ ν : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    ∂_ l (fieldStrength A μ ν) x + ∂_ μ (fieldStrength A ν l) x +
      ∂_ ν (fieldStrength A l μ) x = 0 := by
  rw [deriv_fieldStrength A hA, deriv_fieldStrength A hA, deriv_fieldStrength A hA]
  have h1 := congrFun (deriv_commute l μ (A ν) (hA ν)) x
  have h2 := congrFun (deriv_commute μ ν (A l) (hA l)) x
  have h3 := congrFun (deriv_commute ν l (A μ) (hA μ)) x
  simp only [Pi.sub_apply]
  linarith

/-- **(2) Charge conservation from antisymmetry alone:** for any antisymmetric C²
    field G and any weights c (the diagonal metric), Σ_μν c_μ c_ν ∂_μ∂_ν G_μν = 0. -/
theorem double_divergence_zero (G : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → SpaceTime d → ℝ)
    (hG : ∀ μ ν, ContDiff ℝ 2 (G μ ν)) (hanti : ∀ μ ν, G ν μ = -G μ ν)
    (c : Fin 1 ⊕ Fin d → ℝ) (x : SpaceTime d) :
    ∑ μ, ∑ ν, c μ * c ν * ∂_ μ (∂_ ν (G μ ν)) x = 0 := by
  have key : ∀ μ ν, c μ * c ν * ∂_ μ (∂_ ν (G μ ν)) x =
      -(c ν * c μ * ∂_ ν (∂_ μ (G ν μ)) x) := by
    intro μ ν
    rw [hanti ν μ, deriv_neg', deriv_neg', deriv_commute μ ν (G ν μ) (hG ν μ)]
    simp only [Pi.neg_apply]
    ring
  have hswap : ∑ μ, ∑ ν, c μ * c ν * ∂_ μ (∂_ ν (G μ ν)) x =
      -∑ μ, ∑ ν, c μ * c ν * ∂_ μ (∂_ ν (G μ ν)) x := by
    calc ∑ μ, ∑ ν, c μ * c ν * ∂_ μ (∂_ ν (G μ ν)) x
        = ∑ μ, ∑ ν, -(c ν * c μ * ∂_ ν (∂_ μ (G ν μ)) x) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => key μ ν
      _ = -∑ ν, ∑ μ, c ν * c μ * ∂_ ν (∂_ μ (G ν μ)) x := by
          rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
  linarith

/-- The 5D current is conserved (equation [e]) for the field strength of a C³
    potential. -/
theorem current_conserved (A : Fin 1 ⊕ Fin d → SpaceTime d → ℝ)
    (hA : ∀ ν, ContDiff ℝ 3 (A ν)) (c : Fin 1 ⊕ Fin d → ℝ) (x : SpaceTime d) :
    ∑ μ, ∑ ν, c μ * c ν * ∂_ μ (∂_ ν (fieldStrength A μ ν)) x = 0 := by
  refine double_divergence_zero (fieldStrength A) (fun μ ν => ?_)
    (fun μ ν => fieldStrength_antisymm A μ ν) c x
  exact (contDiff_deriv μ (A ν) (n := 2) (hA ν)).sub (contDiff_deriv ν (A μ) (n := 2) (hA μ))

/-! ## (3) Reduction at d = 4 when nothing depends on the mass coordinate -/

/-- The mass axis of DT's space-time-mass manifold. -/
abbrev mass : Fin 1 ⊕ Fin 4 := Sum.inr (Fin.last 3)

/-- If ∂_4 A = 0, every second derivative ∂_4 ∂_μ A_ν vanishes. -/
lemma deriv_mass_deriv (A : Fin 1 ⊕ Fin 4 → SpaceTime 4 → ℝ)
    (hA : ∀ ν, ContDiff ℝ 2 (A ν)) (h4 : ∀ ν, ∂_ mass (A ν) = 0) (μ ν : Fin 1 ⊕ Fin 4) :
    ∂_ mass (∂_ μ (A ν)) = 0 := by
  rw [deriv_commute mass μ (A ν) (hA ν), h4 ν]
  exact SpaceTime.deriv_zero μ

/-- If ∂_4 A = 0, then ∂_4 F_μν = 0 for every component. -/
lemma deriv_mass_fieldStrength (A : Fin 1 ⊕ Fin 4 → SpaceTime 4 → ℝ)
    (hA : ∀ ν, ContDiff ℝ 2 (A ν)) (h4 : ∀ ν, ∂_ mass (A ν) = 0) (μ ν : Fin 1 ⊕ Fin 4) :
    ∂_ mass (fieldStrength A μ ν) = 0 := by
  rw [deriv_fieldStrength A hA, deriv_mass_deriv A hA h4, deriv_mass_deriv A hA h4, sub_zero]

/-- **(3a) The 5D divergence is the 4D divergence:** with ∂_4 A = 0, the term
    c_4 ∂_4 F_μ4 (the V-field's entry into the source equations) is zero, so only
    the space-time indices (time and `castSucc` of x, y, z) remain. -/
theorem divergence_reduces (A : Fin 1 ⊕ Fin 4 → SpaceTime 4 → ℝ)
    (hA : ∀ ν, ContDiff ℝ 2 (A ν)) (h4 : ∀ ν, ∂_ mass (A ν) = 0)
    (c : Fin 1 ⊕ Fin 4 → ℝ) (μ : Fin 1 ⊕ Fin 4) (x : SpaceTime 4) :
    ∑ ν, c ν * ∂_ ν (fieldStrength A μ ν) x =
      c (Sum.inl 0) * ∂_ (Sum.inl 0) (fieldStrength A μ (Sum.inl 0)) x +
      ∑ k : Fin 3, c (Sum.inr k.castSucc) *
        ∂_ (Sum.inr k.castSucc) (fieldStrength A μ (Sum.inr k.castSucc)) x := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_castSucc (n := 3)]
  have h : ∂_ (Sum.inr (Fin.last 3)) (fieldStrength A μ (Sum.inr (Fin.last 3))) x = 0 :=
    congrFun (deriv_mass_fieldStrength A hA h4 μ mass) x
  rw [h, mul_zero, add_zero]

/-- **(3b) The Bianchi components with one mass index involve V only:** with
    ∂_4 A = 0, ∂_a F_b4 + ∂_b F_4a = 0 (curl V = 0, no ∂B/∂γ term). -/
theorem bianchi_mass_reduces (A : Fin 1 ⊕ Fin 4 → SpaceTime 4 → ℝ)
    (hA : ∀ ν, ContDiff ℝ 2 (A ν)) (h4 : ∀ ν, ∂_ mass (A ν) = 0)
    (a b : Fin 1 ⊕ Fin 4) (x : SpaceTime 4) :
    ∂_ a (fieldStrength A b mass) x + ∂_ b (fieldStrength A mass a) x = 0 := by
  have hb := bianchi A hA a b mass x
  have h0 := congrFun (deriv_mass_fieldStrength A hA h4 a b) x
  simp only [Pi.zero_apply] at h0
  linarith

/-! ## (4) Counting the components -/

/-- 10 Bianchi components in 5D = 4 space-time + 6 with a mass index. -/
theorem bianchi_count : Nat.choose 5 3 = Nat.choose 4 3 + Nat.choose 4 2 := by decide

/-- 5 source components = 4 Maxwell (Gauss, Ampère) + 1 for J⁴. -/
theorem source_count : Fintype.card (Fin 1 ⊕ Fin 4) = Fintype.card (Fin 1 ⊕ Fin 3) + 1 := by
  simp

end DTWilliams.SevenToFourMaxwell
