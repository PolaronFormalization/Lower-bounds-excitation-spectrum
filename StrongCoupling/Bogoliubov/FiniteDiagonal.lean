module

public import Mathlib.Data.Fin.Embedding
public import StrongCoupling.Analysis.MinMax.Diagonal
public import StrongCoupling.Bogoliubov.FiniteModes
public import StrongCoupling.Bogoliubov.Occupations

/-!
# Occupation coordinates for the truncated forms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys StrongCoupling.Pekar
open Fock StrongCoupling.Oscillator
open scoped ENNReal InnerProductSpace Classical
namespace StrongCoupling.Bogoliubov

abbrev FiniteOccupation (M : ℕ) := (Fin M → ℕ) × ((Fin 3 ⊕ ℕ) →₀ ℕ)

def finiteInverseCoordinates (M : ℕ) : NumberRoot →ₗ[ℂ]
    FiniteModeCoordinates M ((Fin 3 ⊕ ℕ) →₀ ℕ) :=
  (finiteModeCoordinateUnitary (finiteModeBasis M)).toLinearMap.comp
    ((finiteSqueezing M).symm.toLinearMap.comp (numberPower (1/2)).domain.subtype)

/-- Diagonal coordinates C_M W_M⁻¹ on the square-root number domain. -/
def finiteDiagonalCoordinates (M : ℕ) :
    NumberRoot →ₗ[ℂ] (FiniteOccupation M → ℂ) where
  toFun u p := finiteInverseCoordinates M u p
  map_add' u v := by
    funext p
    change finiteInverseCoordinates M (u+v) p =
      finiteInverseCoordinates M u p + finiteInverseCoordinates M v p
    rw [(finiteInverseCoordinates M).map_add]
    rfl
  map_smul' a u := by
    funext p
    change finiteInverseCoordinates M (a • u) p = a * finiteInverseCoordinates M u p
    rw [(finiteInverseCoordinates M).map_smul]
    rfl

@[simp] theorem finiteDiagonalCoordinates_apply (M : ℕ)
    (u : NumberRoot) (p : FiniteOccupation M) :
    finiteDiagonalCoordinates M u p =
      finiteModeCoordinateUnitary (finiteModeBasis M) ((finiteSqueezing M).symm u.val) p := rfl

/-- Parseval's identity for the ambient norm used in the min–max theorem. -/
theorem finiteDiagonalCoordinates_norm_hasSum (M : ℕ) (u : NumberRoot) :
    HasSum (fun p : FiniteOccupation M => ‖finiteDiagonalCoordinates M u p‖ ^ 2) (‖u‖ ^ 2) := by
  change HasSum (fun p : FiniteOccupation M => ‖finiteDiagonalCoordinates M u p‖ ^ 2) (‖u.val‖ ^ 2)
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (finiteModeCoordinateUnitary (finiteModeBasis M) ((finiteSqueezing M).symm u.val))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    finiteDiagonalCoordinates_apply] using h

/-- Exact finite squeezing series, now for b_M itself on its ambient-norm domain. -/
theorem finiteDiagonalCoordinates_diagonal_hasSum (M : ℕ) (u : NumberRoot) :
    HasSum (fun p : FiniteOccupation M => finiteModeDiagonalWeight (finiteModeCoupling M) p *
      ‖finiteDiagonalCoordinates M u p‖ ^ 2) (Form.diagonal (truncatedQuadraticForm M) u) := by
  let v := numberRootCoordinates (finiteModePhysicalInverseNumberInput (finiteModeBasis M)
    (finiteModeCoupling M) (finiteModeCoupling_lt_one M) u)
  have hv : numberEmbedding v = (finiteSqueezing M).symm u.val := by
    rw [numberEmbedding_coordinates]
    rfl
  have hw : finiteModeDilationGraphMap (finiteModeBasis M) (finiteModeCoupling M)
      (finiteModeCoupling_lt_one M) v = numberRootEquiv u := by
    apply quadraticCoerciveForm.embedding_injective
    change numberEmbedding
      (finiteModeDilationGraphLinear (finiteModeBasis M) (finiteModeCoupling M)
        (finiteModeCoupling_lt_one M) v) = numberEmbedding (numberRootEquiv u)
    rw [finiteModeDilationGraph_embedding, numberEmbedding_equiv, hv]
    exact (finiteSqueezing M).apply_symm_apply u.val
  have h := finiteModeDilation_energy_hasSum (finiteModeBasis M) (finiteModeCoupling M)
    (finiteModeCoupling_lt_one M) v
  rw [hv, hw, finiteModeQuadraticEnergy_eq, ← truncatedQuadraticForm_diagonal M u] at h
  simpa only [finiteDiagonalCoordinates_apply] using h

/-- Squeezed occupation vectors give the unit coordinates of the trial space. -/
theorem finiteDiagonalCoordinates_single (M : ℕ) (m : Fin M → ℕ)
    (q : (Fin 3 ⊕ ℕ) →₀ ℕ) (p : FiniteOccupation M) :
    finiteDiagonalCoordinates M
      (finiteModeDilationOccupationInput (finiteModeBasis M) (finiteModeCoupling M)
        (finiteModeCoupling_lt_one M) ((finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm (m,q))) p =
      if p = (m,q) then 1 else 0 := by
  rw [finiteDiagonalCoordinates_apply, finiteModeDilationOccupationInput_val]
  change finiteModeCoordinateUnitary (finiteModeBasis M)
    ((finiteSqueezing M).symm ((finiteSqueezing M)
      (occupationFockVector (finiteModeBasis M) ((finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm (m,q))))) p = _
  rw [LinearIsometryEquiv.symm_apply_apply, finiteModeCoordinateUnitary_occupation]
  by_cases hp : p = (m,q) <;> simp [lp.single_apply, hp]

/-- Extend selected occupations by zero beyond the first M internal modes. -/
def finiteOccupationExtension (M : ℕ) (m : Fin M → ℕ) : Occupation :=
  Finsupp.embDomain (Fin.valEmbedding : Fin M ↪ ℕ) (Finsupp.equivFunOnFinite.symm m)

@[simp] theorem finiteOccupationExtension_apply (M : ℕ) (m : Fin M → ℕ) (i : Fin M) :
    finiteOccupationExtension M m i.val = m i :=
  Finsupp.embDomain_apply_self (Fin.valEmbedding : Fin M ↪ ℕ) (Finsupp.equivFunOnFinite.symm m) i

/-- Restriction followed by extension preserves occupations supported in the cutoff. -/
theorem finiteOccupationExtension_restrict (M : ℕ) (m : Occupation)
    (hm : m.support ⊆ Finset.range M) :
    finiteOccupationExtension M (fun i : Fin M => m i.val) = m := by
  have hs : (m.support : Set ℕ) ⊆ Set.range (Fin.valEmbedding : Fin M ↪ ℕ) := by
    intro n hn
    exact ⟨⟨n, Finset.mem_range.mp (hm hn)⟩, rfl⟩
  have he : Finsupp.equivFunOnFinite.symm (fun i : Fin M => m i.val) =
      Finsupp.comapDomain (Fin.valEmbedding : Fin M ↪ ℕ) m Fin.valEmbedding.injective.injOn := by
    apply Finsupp.ext
    intro i
    rfl
  unfold finiteOccupationExtension
  rw [he]
  exact Finsupp.embDomain_comapDomain hs

/-- The energy of the extension by zero is the selected finite sum. -/
theorem finiteOccupationExtension_diagonal (M : ℕ) (m : Fin M → ℕ) :
    occupationEnergy (finiteOccupationExtension M m) =
      ∑ i : Fin M, internalModeFrequency i.val * m i := by
  unfold occupationEnergy finiteOccupationExtension
  rw [Finsupp.sum_embDomain]
  exact Finsupp.sum_fintype _ _ (by simp)

/-- The diagonal weight is precisely the selected occupation energy plus the residual number and finite shift. -/
theorem finiteDiagonalWeight_eq (M : ℕ) (p : FiniteOccupation M) :
    finiteModeDiagonalWeight (finiteModeCoupling M) p =
      finiteBogoliubovCorrection M + occupationEnergy (finiteOccupationExtension M p.1) +
        ((p.2.sum (fun _ n => n) : ℕ) : ℝ) := by
  rw [finiteOccupationExtension_diagonal]
  rfl

/-- The finite shift is a global lower bound, including every residual occupation. -/
theorem finiteDiagonalWeight_lower (M : ℕ) (p : FiniteOccupation M) :
    finiteBogoliubovCorrection M ≤ finiteModeDiagonalWeight (finiteModeCoupling M) p := by
  rw [finiteDiagonalWeight_eq]
  have hE := occupationEnergy_nonneg (finiteOccupationExtension M p.1)
  have hN : 0 ≤ ((p.2.sum (fun _ n => n) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

end StrongCoupling.Bogoliubov

end
