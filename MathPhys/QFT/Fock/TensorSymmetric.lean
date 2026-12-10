module

public import MathPhys.QFT.Fock.Exponential

/-!
# Symmetric multilinear tensors

The symmetrized product is a continuous symmetric multilinear map of norm
at most one. Its diagonal is the tensor power used in exponential vectors.
The zero-fold product is the scalar vacuum one.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

theorem tensor_permutation (n : ℕ) (f : Fin n → OneParticleSpace)
    (τ : Equiv.Perm (Fin n)) :
    permutation n τ (tensor n f) = tensor n (fun i => f (τ.symm i)) := by
  apply Lp.ext
  filter_upwards [permutation_ae n τ (tensor n f),
    (permute_preserving n τ).quasiMeasurePreserving.ae (tensor_ae n f),
    tensor_ae n (fun i => f (τ.symm i))] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [tensorRep,permute_eq]
  exact Fintype.prod_equiv τ _ _ (fun i => by simp)

theorem symmetrizer_permutation (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    symmetrizer n (permutation n τ u) = symmetrizer n u := by
  rw [symmetrizer_apply, symmetrizer_apply]
  simp_rw [permutation_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)

/-- The symmetric product of `n` one-particle vectors, including scalar vacuum. -/
def symmetricTensor : (n : ℕ) →
    ContinuousMultilinearMap ℂ (fun _ : Fin n => OneParticleSpace) (Sector n)
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 => OneParticleSpace) (1 : ℂ)
  | n+1 => (symmetricProjection (n+1)).compContinuousMultilinearMap (tensorContinuous (n+1))

theorem symmetricTensor_norm (n : ℕ) : ‖symmetricTensor n‖ ≤ 1 := by
  cases n with
  | zero =>
    change ‖ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 => OneParticleSpace) (1 : ℂ)‖ ≤ 1
    rw [ContinuousMultilinearMap.norm_constOfIsEmpty,norm_one]
  | succ n =>
    apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
    intro f
    change ‖symmetrizer (n+1) (tensor (n+1) f)‖ ≤ 1 * ∏ i, ‖f i‖
    rw [one_mul, ← tensor_norm]
    exact symmetrizer_norm_le _ _

theorem symmetricTensor_permutation (n : ℕ) (f : Fin n → OneParticleSpace)
    (τ : Equiv.Perm (Fin n)) :
    symmetricTensor n (fun i => f (τ.symm i)) = symmetricTensor n f := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Subtype.ext
    change symmetrizer (n+1) (tensor (n+1) (fun i => f (τ.symm i))) = _
    rw [← tensor_permutation, symmetrizer_permutation]
    rfl

theorem symmetricTensor_diagonal (n : ℕ) (g : OneParticleSpace) :
    symmetricTensor n (fun _ => g) = tensorPower n g := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Subtype.ext
    exact symmetrizer_of_fixed (n+1) _ (diagonalTensor_fixed (n+1) g)

theorem tensorPower_smul (n : ℕ) (z : ℂ) (g : OneParticleSpace) :
    tensorPower n (z • g) = z^n • tensorPower n g := by
  rw [← symmetricTensor_diagonal, ← symmetricTensor_diagonal]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

end Fock
