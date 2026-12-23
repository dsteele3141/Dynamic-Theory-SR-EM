/- Written for the Explainer page on the speed c; not part of release v1. The statement was written by an
   independent model from the page's sentence: tr(F η F η) = 2(E² − B²) and det(F η) = −(E·B)². -/
import Layer2.Lean.LorentzCovariance
import Layer2.Lean.RelativisticLorentzUniqueness
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Physlib.Relativity.LorentzGroup.Basic


open Matrix minkowskiMatrix
namespace RT

abbrev Idx (d : ℕ) := Fin 1 ⊕ Fin d
abbrev Vec (d : ℕ) := Idx d → ℝ
abbrev Mat (d : ℕ) := Matrix (Idx d) (Idx d) ℝ

/-- The Minkowski matrix η in signature (+, −, …, −). -/
def metric (d : ℕ) : Mat d :=
  Matrix.diagonal (fun i : Idx d => if i = Sum.inl 0 then (1 : ℝ) else -1)



/-- The time column restricted to spatial rows. -/
def electric (F : Mat 3) : Fin 3 → ℝ :=
  fun i => F (Sum.inr i) (Sum.inl 0)

/-- The spatial entries F^{zy}, F^{xz}, F^{yx}, in that order. -/
def magnetic (F : Mat 3) : Fin 3 → ℝ :=
  ![F (Sum.inr 2) (Sum.inr 1),
    F (Sum.inr 0) (Sum.inr 2),
    F (Sum.inr 1) (Sum.inr 0)]


/-! ### Glue: blind statements from the released theorems (`DTWilliams.LorentzCovariance`), and back -/
section glue
open DTWilliams.LorentzCovariance

lemma metric_eq (d : ℕ) : metric d = (η : Mat d) := by
  rw [minkowskiMatrix.as_diagonal, metric]
  congr 1
  funext i
  rcases i with i | i
  · fin_cases i; simp
  · simp

lemma mem_iff {d : ℕ} (Λ : Mat d) : Λ ∈ LorentzGroup d ↔ Λᵀ * metric d * Λ = metric d := by
  rw [metric_eq]; exact LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self Λ

def e4 : Fin 4 ≃ Fin 1 ⊕ Fin 3 := (finSumFinEquiv (m := 1) (n := 3)).symm

theorem S1c_proved (F : Mat 3) (hF : Fᵀ = -F) :
    let E := electric F
    let B := magnetic F
    Matrix.trace (F * metric 3 * F * metric 3) =
        2 * ((E ⬝ᵥ E) - (B ⬝ᵥ B)) ∧
      Matrix.det (F * metric 3) = -((E ⬝ᵥ B) ^ 2) := by
  intro E B
  have sk : ∀ i j, F i j = -F j i := fun i j => congrFun (congrFun hF j) i
  have dg : ∀ i, F i i = 0 := fun i => by have := sk i i; linarith
  have key : (F * metric 3).submatrix e4 e4 =
      !![0, E 0, E 1, E 2; E 0, 0, B 2, -B 1; E 1, -B 2, 0, B 0; E 2, B 1, -B 0, 0] := by
    have ent : ∀ i j, (F * metric 3) i j = F i j * (if j = Sum.inl 0 then (1:ℝ) else -1) := by
      intro i j; rw [metric, Matrix.mul_diagonal]
    have e0 : e4 0 = Sum.inl 0 := rfl
    have e1 : e4 1 = Sum.inr 0 := rfl
    have e2 : e4 2 = Sum.inr 1 := rfl
    have e3 : e4 3 = Sum.inr 2 := rfl
    have E0 : ∀ i, E i = F (Sum.inr i) (Sum.inl 0) := fun _ => rfl
    have B0 : B 0 = F (Sum.inr 2) (Sum.inr 1) := rfl
    have B1 : B 1 = F (Sum.inr 0) (Sum.inr 2) := rfl
    have B2 : B 2 = F (Sum.inr 1) (Sum.inr 0) := rfl
    have s1 := sk (Sum.inl 0) (Sum.inr 0)
    have s2 := sk (Sum.inl 0) (Sum.inr 1)
    have s3 := sk (Sum.inl 0) (Sum.inr 2)
    have s4 := sk (Sum.inr 0) (Sum.inr 1)
    have s5 := sk (Sum.inr 1) (Sum.inr 2)
    have s6 := sk (Sum.inr 2) (Sum.inr 0)
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [ent, e0, e1, e2, e3, E0, B0, B1, B2, dg, s1, s2, s3, s4, s5, s6]
  have htr : Matrix.trace (F * metric 3 * F * metric 3)
      = Matrix.trace ((F * metric 3).submatrix e4 e4 * (F * metric 3).submatrix e4 e4) := by
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc (F * metric 3) F]
    exact (Equiv.sum_comp e4 fun i => (F * metric 3 * (F * metric 3)) i i).symm
  constructor
  · rw [htr, key]
    simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply, dotProduct]; ring
  · rw [← Matrix.det_submatrix_equiv_self e4, key]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, dotProduct]; ring

end glue

end RT

#print axioms RT.S1c_proved
