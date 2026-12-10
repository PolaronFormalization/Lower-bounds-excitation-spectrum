module

public import MathPhys.Analysis.Forms.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Ring

/-!
# Hermitian cross forms

Two linear maps `A,B : Q → H` determine the Hermitian form
`⟪A u, B v⟫ + ⟪B u, A v⟫`. Its diagonal is controlled by the product of
the two graph norms, or by a weighted sum of their squares. The same
estimate holds for finite sums of such pairs. These elementary bounds
are useful when singular interactions are represented as commutator forms.
No symmetry, domain extension or boundedness of `A` and `B` is assumed.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.Form

variable {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pull back the two arguments of an inner product along separate linear maps. -/
def pairing (A B : Q →ₗ[ℂ] H) : Form Q :=
  ((innerₛₗ ℂ).comp A).compl₂ B

@[simp] theorem pairing_apply (A B : Q →ₗ[ℂ] H) (u v : Q) :
    pairing A B u v = ⟪A u, B v⟫_ℂ := rfl

/-- The Hermitian cross form of a pair of linear maps. -/
def cross (A B : Q →ₗ[ℂ] H) : Form Q := pairing A B + pairing B A

@[simp] theorem cross_apply (A B : Q →ₗ[ℂ] H) (u v : Q) :
    cross A B u v = ⟪A u, B v⟫_ℂ + ⟪B u, A v⟫_ℂ := rfl

theorem cross_hermitian (A B : Q →ₗ[ℂ] H) : (cross A B).IsHermitian := by
  intro u v
  simp only [cross_apply, star_add, Complex.star_def, inner_conj_symm, add_comm]

theorem cross_bound (A B : Q →ₗ[ℂ] H) (u v : Q) :
    ‖cross A B u v‖ ≤ ‖A u‖ * ‖B v‖ + ‖B u‖ * ‖A v‖ := by
  exact (norm_add_le _ _).trans
    (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

theorem cross_diagonal_bound (A B : Q →ₗ[ℂ] H) (u : Q) :
    ‖cross A B u u‖ ≤ 2 * ‖A u‖ * ‖B u‖ := by
  convert cross_bound A B u u using 1; ring

/-- Weighted Cauchy–Schwarz bounds the diagonal by separate quadratic energies. -/
theorem cross_diagonal_le (A B : Q →ₗ[ℂ] H) (u : Q) {δ : ℝ} (hδ : 0 < δ) :
    ‖cross A B u u‖ ≤ δ * ‖A u‖ ^ 2 + δ⁻¹ * ‖B u‖ ^ 2 :=
  (cross_diagonal_bound A B u).trans (two_mul_le_add_mul_sq (a := ‖A u‖) (b := ‖B u‖) hδ)

variable {ι : Type*}

/-- A finite sum of Hermitian cross forms. -/
def crossSum (s : Finset ι) (A B : ι → Q →ₗ[ℂ] H) : Form Q :=
  ∑ j ∈ s, cross (A j) (B j)

@[simp] theorem crossSum_apply (s : Finset ι) (A B : ι → Q →ₗ[ℂ] H) (u v : Q) :
    crossSum s A B u v = ∑ j ∈ s, (⟪A j u, B j v⟫_ℂ + ⟪B j u, A j v⟫_ℂ) := by
  simp only [crossSum, LinearMap.sum_apply, cross_apply]

theorem crossSum_hermitian (s : Finset ι) (A B : ι → Q →ₗ[ℂ] H) :
    (crossSum s A B).IsHermitian := by
  intro u v
  simp only [crossSum_apply, star_sum, star_add, Complex.star_def, inner_conj_symm,
    add_comm]

/-- The finite-sum bound uses the sums of squared graph norms. -/
theorem crossSum_diagonal_le (s : Finset ι) (A B : ι → Q →ₗ[ℂ] H)
    (u : Q) {δ : ℝ} (hδ : 0 < δ) :
    ‖crossSum s A B u u‖ ≤
      δ * (∑ j ∈ s, ‖A j u‖ ^ 2) + δ⁻¹ * (∑ j ∈ s, ‖B j u‖ ^ 2) := by
  calc
    _ = ‖∑ j ∈ s, cross (A j) (B j) u u‖ := by
      simp only [crossSum, LinearMap.sum_apply]
    _ ≤ ∑ j ∈ s, ‖cross (A j) (B j) u u‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, (δ * ‖A j u‖ ^ 2 + δ⁻¹ * ‖B j u‖ ^ 2) :=
      Finset.sum_le_sum (fun j _ => cross_diagonal_le (A j) (B j) u hδ)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end MathPhys.Form
