/-
  Lorentz covariance of the reduced field equations and of the force law,
  over Physlib's Lorentz group (S1 of the SR-EM project).

  Supplementary Materials (SR-EM): step [S1], Sec. S4 (code index: Sec. S8).

  Source: P. E. Williams, LA-8370-MS (LASL, 1980), eqs (17)-(19) (arc length
  ds = c dt; x0 = ct; the near-equilibrium metric "reduces ... to the metric of
  Minkowski's space-time manifold"), eqs (68)-(70) (field equations), p.97
  (force density). Sage companion: `Layer2/Sage/lorentz_group_covariance.sage`.

  Purpose. The Sage script checks covariance for explicit boosts. This file
  proves it for EVERY element of Physlib's `LorentzGroup d`, the matrices Λ with
  Λᵀ η Λ = η, in any dimension d (d = 3: space-time; d = 4: DT's
  space-time-mass manifold, whose metric is Physlib's `minkowskiMatrix` at d = 4
  by `PhyslibBridge.gMetric_eq_minkowskiMatrix`). With the contravariant field
  tensor transforming as F ↦ Λ F Λᵀ and four-velocity as u ↦ Λ u:

  (1) antisymmetry of F is preserved;
  (2) the Minkowski norm of u is preserved (proper time is frame-independent);
  (3) the force law f = F η u is covariant: f ↦ Λ f;
  (4) tr(F η F η) is invariant (∝ E² − B² at d = 3);
  (5) det(F η) is invariant (= (E·B)² at d = 3, since det Λ = ±1);
  (6) a 4D Lorentz transformation, extended by 1 on the mass axis, is a 5D one,
      so so(1,3) sits inside the 5D group as the subgroup fixing the mass axis.

  Physlib boosts (`LorentzGroup.boost`) are elements of `LorentzGroup d`, so all
  of (1)-(5) apply to them. Real (+,−,…,−) convention; the Report's x0 = ict
  convention is the same geometry (lorentz_group_covariance.sage, part A).
-/

import Physlib.Relativity.LorentzGroup.Basic
import Physlib.Relativity.LorentzGroup.Proper
import Physlib.Relativity.LorentzGroup.Boosts.Basic

namespace DTWilliams.LorentzCovariance

open Matrix minkowskiMatrix

variable {d : ℕ}

/-- The defining relation of Physlib's Lorentz group, in the form used below. -/
lemma lorentz_rel {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (hΛ : Λ ∈ LorentzGroup d) : Λᵀ * η * Λ = η :=
  (LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self Λ).mp hΛ

/-- **(1) The transform F ↦ Λ F Λᵀ preserves antisymmetry.** -/
theorem field_antisymm_preserved (Λ F : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
    (hF : Fᵀ = -F) : (Λ * F * Λᵀ)ᵀ = -(Λ * F * Λᵀ) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hF]
  simp [Matrix.mul_assoc]

/-- **(2) The Minkowski norm is preserved:** (Λu)·η(Λu) = u·ηu. -/
theorem norm_preserved {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (hΛ : Λ ∈ LorentzGroup d) (u : Fin 1 ⊕ Fin d → ℝ) :
    (Λ *ᵥ u) ⬝ᵥ (η *ᵥ (Λ *ᵥ u)) = u ⬝ᵥ (η *ᵥ u) := by
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
    ← Matrix.mul_assoc, lorentz_rel hΛ, ← dotProduct_mulVec]

/-- **(3) The force law f = F η u is covariant:** with F' = Λ F Λᵀ and u' = Λ u,
    f' = Λ f. -/
theorem force_covariant {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (hΛ : Λ ∈ LorentzGroup d) (F : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
    (u : Fin 1 ⊕ Fin d → ℝ) :
    (Λ * F * Λᵀ * η) *ᵥ (Λ *ᵥ u) = Λ *ᵥ ((F * η) *ᵥ u) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  calc Λ * F * Λᵀ * η * Λ = Λ * F * (Λᵀ * η * Λ) := by simp only [Matrix.mul_assoc]
    _ = Λ * (F * η) := by rw [lorentz_rel hΛ, Matrix.mul_assoc]

/-- The field tensor with one index lowered, transformed: Λ F Λᵀ η = Λ (F η) Λ⁻¹
    in the form Λ (F η) (η Λᵀ η). -/
lemma lowered_conj {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (hΛ : Λ ∈ LorentzGroup d) (F : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    (Λ * F * Λᵀ * η) * (Λ * F * Λᵀ * η) = Λ * (F * η * F) * Λᵀ * η := by
  calc (Λ * F * Λᵀ * η) * (Λ * F * Λᵀ * η)
      = Λ * F * (Λᵀ * η * Λ) * F * Λᵀ * η := by simp only [Matrix.mul_assoc]
    _ = Λ * (F * η * F) * Λᵀ * η := by rw [lorentz_rel hΛ]; simp only [Matrix.mul_assoc]

/-- **(4) tr(F η F η) is Lorentz invariant** (the invariant −2(E² − B²) at d = 3). -/
theorem trace_invariant {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (hΛ : Λ ∈ LorentzGroup d) (F : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    trace ((Λ * F * Λᵀ * η) * (Λ * F * Λᵀ * η)) = trace ((F * η) * (F * η)) := by
  rw [lowered_conj hΛ]
  calc trace (Λ * (F * η * F) * Λᵀ * η) = trace (Λ * ((F * η * F) * Λᵀ * η)) := by
        simp only [Matrix.mul_assoc]
    _ = trace (((F * η * F) * Λᵀ * η) * Λ) := trace_mul_comm _ _
    _ = trace ((F * η * F) * (Λᵀ * η * Λ)) := by simp only [Matrix.mul_assoc]
    _ = trace ((F * η) * (F * η)) := by rw [lorentz_rel hΛ]; simp only [Matrix.mul_assoc]

/-- det Λ² = 1 for a Lorentz matrix. -/
lemma det_sq (Λ : LorentzGroup d) : Λ.1.det * Λ.1.det = 1 := by
  rcases LorentzGroup.det_eq_one_or_neg_one Λ with h | h <;> rw [h] <;> norm_num

/-- **(5) det(F η) is Lorentz invariant** ((E·B)² at d = 3). -/
theorem det_invariant (Λ : LorentzGroup d)
    (F : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    det (Λ.1 * F * Λ.1ᵀ * η) = det (F * η) := by
  simp only [det_mul, det_transpose]
  calc Λ.1.det * F.det * Λ.1.det * det (η : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)
      = (Λ.1.det * Λ.1.det) * (F.det * det (η : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ)) := by
        ring
    _ = F.det * det (η : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) := by rw [det_sq, one_mul]

/-- Physlib's boosts are Lorentz transformations, so (1)-(5) apply to them. -/
example (i : Fin d) (β : ℝ) (hβ : |β| < 1) (u : Fin 1 ⊕ Fin d → ℝ) :
    ((LorentzGroup.boost i β hβ).1 *ᵥ u) ⬝ᵥ (η *ᵥ ((LorentzGroup.boost i β hβ).1 *ᵥ u)) =
      u ⬝ᵥ (η *ᵥ u) :=
  norm_preserved (LorentzGroup.boost i β hβ).2 u

/-! ## (6) 4D Lorentz transformations inside the 5D group

Index the 5D manifold as `Fin 1 ⊕ Fin 4` (time; x, y, z, mass axis = `Fin.last 3`).
A 4D Lorentz matrix Λ on `Fin 1 ⊕ Fin 3` extends by 1 on the mass axis. -/

/-- Index map: (time; x, y, z, mass) ↦ (space-time) ⊕ (mass axis). -/
def splitIdx : Fin 1 ⊕ Fin 4 → (Fin 1 ⊕ Fin 3) ⊕ Fin 1
  | Sum.inl i => Sum.inl (Sum.inl i)
  | Sum.inr j => if h : j.val < 3 then Sum.inl (Sum.inr ⟨j.val, h⟩) else Sum.inr 0

/-- Its inverse. -/
def joinIdx : (Fin 1 ⊕ Fin 3) ⊕ Fin 1 → Fin 1 ⊕ Fin 4
  | Sum.inl (Sum.inl i) => Sum.inl i
  | Sum.inl (Sum.inr k) => Sum.inr k.castSucc
  | Sum.inr _ => Sum.inr (Fin.last 3)

/-- The 5D index split as (space-time) ⊕ (mass axis). -/
def e5 : Fin 1 ⊕ Fin 4 ≃ (Fin 1 ⊕ Fin 3) ⊕ Fin 1 where
  toFun := splitIdx
  invFun := joinIdx
  left_inv := by decide
  right_inv := by decide

/-- The extension of a 4D matrix by 1 on the mass axis. -/
def ext5 (Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℝ :=
  (fromBlocks Λ 0 0 1).submatrix e5 e5

set_option linter.unusedSimpArgs false in
/-- The 5D Minkowski matrix is the 4D one extended by −1 on the mass axis. -/
lemma eta5_split :
    (η : Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℝ) =
      (fromBlocks (η : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) 0 0 (-1)).submatrix e5 e5 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [e5, splitIdx, minkowskiMatrix.as_diagonal, diagonal_apply, fromBlocks]

/-- **(6) A 4D Lorentz transformation, extended by 1 on the mass axis, is a 5D
    Lorentz transformation** (so(1,3) ⊂ so(1,4) as the stabiliser of the mass axis). -/
theorem ext5_mem {Λ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hΛ : Λ ∈ LorentzGroup 3) : ext5 Λ ∈ LorentzGroup 4 := by
  rw [LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self, eta5_split, ext5,
    transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp [lorentz_rel hΛ]

end DTWilliams.LorentzCovariance
