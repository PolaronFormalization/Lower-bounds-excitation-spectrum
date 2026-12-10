module

public import MathPhys.QFT.Fock.TensorSymmetric
public import MathPhys.QFT.Fock.TensorSplit

/-!
# Inserting one factor into a symmetric tensor

The sum of all placements of one distinguished factor is symmetric.
It is `n` times the symmetrization of any one placement. This finite
identity identifies additive one-particle observables on diagonal products
with creation of their multiplied one-particle coefficient.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

/-- Insert `f` in slot `i` and place `g` in every other slot. -/
def insertion (n : ℕ) (i : Fin n) (f g : OneParticleSpace) : AmbientSector n :=
  tensor n (Function.update (fun _ => g) i f)

private theorem update_permutation (n : ℕ) (i : Fin n) (f g : OneParticleSpace)
    (τ : Equiv.Perm (Fin n)) :
    (fun j => Function.update (fun _ => g) i f (τ.symm j)) =
      Function.update (fun _ => g) (τ i) f := by
  funext j
  by_cases hj : j = τ i
  · subst j
    simp
  · have hh : τ.symm j ≠ i := by
      intro h
      apply hj
      exact (τ.apply_symm_apply j).symm.trans (congrArg τ h)
    simp [Function.update_of_ne hj,Function.update_of_ne hh]

theorem permutation_insertion (n : ℕ) (i : Fin n) (f g : OneParticleSpace)
    (τ : Equiv.Perm (Fin n)) :
    permutation n τ (insertion n i f g) = insertion n (τ i) f g := by
  rw [insertion,tensor_permutation,update_permutation]
  rfl

theorem symmetrizer_insertion (n : ℕ) (i j : Fin n) (f g : OneParticleSpace) :
    symmetrizer n (insertion n i f g) = symmetrizer n (insertion n j f g) := by
  have h := symmetrizer_permutation n (Equiv.swap i j) (insertion n i f g)
  rw [permutation_insertion,Equiv.swap_apply_left] at h
  exact h.symm

/-- The sum over all placements of a distinguished one-particle factor. -/
def tensorSum (n : ℕ) (f g : OneParticleSpace) : AmbientSector n := ∑ i, insertion n i f g

theorem tensorSum_fixed (n : ℕ) (f g : OneParticleSpace) : tensorSum n f g ∈ symmetricSector n := by
  intro τ
  rw [tensorSum,map_sum]
  simp_rw [permutation_insertion]
  exact Fintype.sum_equiv τ _ _ (fun _ => rfl)

theorem tensorSum_eq (n : ℕ) (i : Fin n) (f g : OneParticleSpace) :
    tensorSum n f g = (n : ℂ) • symmetrizer n (insertion n i f g) := by
  rw [← symmetrizer_of_fixed n _ (tensorSum_fixed n f g),tensorSum,map_sum]
  simp_rw [symmetrizer_insertion n _ i]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℂ n _).symm

theorem insertion_zero (n : ℕ) (f g : OneParticleSpace) :
    insertion (n+1) 0 f g = prepend f n (tensor n (fun _ => g)) := by
  rw [prepend_tensor,insertion]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

/-- The full insertion sum is exactly `(n+1)` times the symmetrized prepend. -/
theorem tensorSum_succ (n : ℕ) (f g : OneParticleSpace) :
    tensorSum (n+1) f g = (n+1 : ℂ) •
      symmetrizer (n+1) (prepend f n (tensor n (fun _ => g))) := by
  rw [tensorSum_eq (n+1) 0,insertion_zero]
  simp only [Nat.cast_add,Nat.cast_one]

/-- Multiplication of a diagonal tensor by an additive one-particle coefficient. -/
theorem tensorSum_ae (n : ℕ) (m : Momentum → ℂ) (f g : OneParticleSpace)
    (hfg : (fun k => m k * g k) =ᵐ[volume] f) :
    tensorSum n f g =ᵐ[sectorMeasure n]
      fun k => (∑ i, m (k i)) * tensorRep n (fun _ => g) k := by
  have hh (i : Fin n) : ∀ᵐ k ∂sectorMeasure n,
      m (k i) * g (k i) = f (k i) :=
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Momentum)) i).ae hfg
  have ht (i : Fin n) := tensor_ae n (Function.update (fun _ => g) i f)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin n => insertion n i f g),
    ae_all_iff.mpr hh, ae_all_iff.mpr ht] with k hs hm ht
  change (∑ i, insertion n i f g) k = _
  rw [hs]
  simp only [Finset.sum_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change tensor n (Function.update (fun _ => g) i f) k = _
  rw [ht i,tensorRep_update,← hm i,mul_assoc]
  congr 1
  unfold tensorRep
  rw [Finset.sdiff_singleton_eq_erase]
  exact Finset.mul_prod_erase Finset.univ (fun j => g (k j)) (Finset.mem_univ i)

end Fock
