module

public import MathPhys.QFT.Fock.Configuration

/-!
# Permutations of bosonic configurations

Coordinate permutations preserve the product measure. Pullback by such a
permutation is a linear isometry on the actual L² equivalence classes.
This action defines the bosonic symmetric subspace.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

/-- The permutation action `k ↦ k ∘ τ`, as a measurable equivalence. -/
def permute (n : ℕ) (τ : Equiv.Perm (Fin n)) : Configuration n ≃ᵐ Configuration n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => Momentum) τ.symm

theorem permute_apply (n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Configuration n) (i : Fin n) :
    permute n τ k i = k (τ i) := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin n => Momentum) τ.symm k i = k (τ i)
  simpa only [Equiv.symm_apply_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => Momentum) τ.symm k (τ i)

theorem permute_eq (n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Configuration n) :
    permute n τ k = fun i => k (τ i) := funext (permute_apply n τ k)

/-- Coordinate permutations preserve the sector measure. -/
theorem permute_preserving (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permute n τ) (sectorMeasure n) (sectorMeasure n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Momentum)) τ.symm

/-- The isometric permutation action on the ambient sector. -/
def permutation (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    AmbientSector n →ₗᵢ[ℂ] AmbientSector n :=
  Lp.compMeasurePreservingₗᵢ ℂ (permute n τ) (permute_preserving n τ)

/-- Pullback agrees almost everywhere with the corresponding coordinate action. -/
theorem permutation_ae (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    permutation n τ u =ᵐ[sectorMeasure n] (fun k => u (permute n τ k)) :=
  Lp.coeFn_compMeasurePreserving u (permute_preserving n τ)

theorem permutation_fixed_iff (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    permutation n τ u = u ↔ (fun k => u (permute n τ k)) =ᵐ[sectorMeasure n] u := by
  constructor
  · intro h
    have he : (permutation n τ u : Configuration n → ℂ) =ᵐ[sectorMeasure n] u :=
      Filter.EventuallyEq.of_eq (congrArg (fun v : AmbientSector n => (v : Configuration n → ℂ)) h)
    exact (permutation_ae n τ u).symm.trans he
  · intro h
    apply Lp.ext
    exact (permutation_ae n τ u).trans h

/-- The identity permutation acts as the identity on the ambient sector. -/
@[simp] theorem permutation_one (n : ℕ) (u : AmbientSector n) :
    permutation n 1 u = u := by
  change Lp.compMeasurePreserving _ _ u = u
  have he : (permute n 1 : Configuration n → Configuration n) = id := by
    funext k i
    simp [permute_apply]
  simp only [he, Lp.compMeasurePreserving_id_apply]

/-- Composition agrees with multiplication of the coordinate permutations. -/
theorem permutation_mul (n : ℕ) (τ σ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    permutation n τ (permutation n σ u) = permutation n (τ * σ) u := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : (permute n σ : Configuration n → Configuration n) ∘ permute n τ =
      permute n (τ * σ) := by
    funext k i
    simp only [Function.comp_apply, permute_apply, Equiv.Perm.mul_apply]
  simp only [he]
  rfl

/-- A permutation and its inverse act inversely on the L² equivalence classes. -/
@[simp] theorem permutation_inv (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    permutation n τ⁻¹ (permutation n τ u) = u := by
  rw [permutation_mul, inv_mul_cancel, permutation_one]

/-- Coordinate permutations are unitary on the ambient sector. -/
def permutationUnitary (n : ℕ) (τ : Equiv.Perm (Fin n)) : AmbientSector n ≃ₗᵢ[ℂ] AmbientSector n :=
  LinearIsometryEquiv.ofSurjective (permutation n τ) (fun u =>
    ⟨permutation n τ⁻¹ u, by rw [permutation_mul, mul_inv_cancel, permutation_one]⟩)

/-- The adjoint of a permutation acts by the inverse permutation. -/
theorem permutation_pairing (n : ℕ) (τ : Equiv.Perm (Fin n)) (u v : AmbientSector n) :
    ⟪permutation n τ u, v⟫_ℂ = ⟪u, permutation n τ⁻¹ v⟫_ℂ := by
  have h := (permutation n τ).inner_map_map u (permutation n τ⁻¹ v)
  rw [permutation_mul, mul_inv_cancel, permutation_one] at h
  exact h

end Fock
