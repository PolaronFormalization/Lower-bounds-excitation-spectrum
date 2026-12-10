module

public import StrongCoupling.Analysis.Oscillator.FiniteMode.Profiles
public import StrongCoupling.Fock.FiniteMode.Actions

/-!
# Transformed creation and annihilation profiles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace Classical
open StrongCoupling.Oscillator
namespace Fock
variable {K : Type*} {M : ℕ}

/-- The full-domain physical annihilator replaces exactly its one-mode factor. -/
theorem finiteMode_annihilation_product_profile
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (i : Fin M)
    (f : Fin M → OneModeCoordinates) (j : K →₀ ℕ)
    (u : NumberRoot) (c : oneModeNumberDomain)
    (hc : f i = c.val) (hu : HasModeProductCoefficients f j (finiteModeCoordinateUnitary b u.val)) :
    HasModeProductCoefficients (Function.update f i (oneModeAnnihilationCoordinates c)) j
      (finiteModeCoordinateUnitary b
        (annihilationOnRoot (b (Sum.inl i)) u)) := by
  apply modeProduct_shift_profile f i j _ _ (oneModeAnnihilationCoordinates c)
    (fun n => n+1) (fun n => (Real.sqrt (n+1 : ℝ) : ℂ)) hu
  · intro n
    rw [oneModeAnnihilationCoordinates_apply, hc]
  · intro m k
    exact finiteMode_annihilation_coefficient b i m k u

/-- The creator has the same product property, including its zero boundary. -/
theorem finiteMode_creation_product_profile
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (i : Fin M)
    (f : Fin M → OneModeCoordinates) (j : K →₀ ℕ)
    (u : NumberRoot) (c : oneModeNumberDomain)
    (hc : f i = c.val) (hu : HasModeProductCoefficients f j (finiteModeCoordinateUnitary b u.val)) :
    HasModeProductCoefficients (Function.update f i (oneModeCreationCoordinates c)) j
      (finiteModeCoordinateUnitary b
        (creationOnRoot (b (Sum.inl i)) u)) := by
  apply modeProduct_shift_profile f i j _ _ (oneModeCreationCoordinates c)
    (fun n => n-1) (fun n => if n = 0 then 0 else (Real.sqrt (n : ℝ) : ℂ)) hu
  · intro n
    rw [oneModeCreationCoordinates_apply, hc]
    by_cases hn : n = 0 <;> simp [hn]
  · intro m k
    rw [finiteMode_creation_coefficient]
    by_cases hn : m i = 0 <;> simp [hn]

/-- The physical field replaces the selected factor by the canonical a+a† output. -/
theorem finiteMode_field_product_profile
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (i : Fin M)
    (f : Fin M → OneModeCoordinates) (j : K →₀ ℕ)
    (u : NumberRoot) (c : oneModeNumberDomain)
    (hc : f i = c.val) (hu : HasModeProductCoefficients f j (finiteModeCoordinateUnitary b u.val)) :
    HasModeProductCoefficients (Function.update f i (oneModeFieldCoordinates c)) j
      (finiteModeCoordinateUnitary b (field (b (Sum.inl i)) u)) := by
  have h := modeProduct_add_selected f i j _ _ _ _
    (finiteMode_annihilation_product_profile b i f j u c hc hu)
    (finiteMode_creation_product_profile b i f j u c hc hu)
  rw [← oneModeFieldCoordinates_eq_add] at h
  intro m k
  have hx := h m k
  change finiteModeCoordinateUnitary b
      (annihilationOnRoot (b (Sum.inl i)) u) (m,k) +
    finiteModeCoordinateUnitary b
      (creationOnRoot (b (Sum.inl i)) u) (m,k) = _ at hx
  rw [finiteMode_annihilation_coefficient, finiteMode_creation_coefficient] at hx
  exact (finiteMode_field_coefficient b i m k u).trans hx

/-- The annihilation output is a transformed block, including its infinite tail. -/
theorem finiteMode_annihilation_transformed_block
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (i : Fin M) (m : Fin M → ℕ) (j : K →₀ ℕ)
    (u : NumberRoot) (c : oneModeNumberDomain)
    (hc : c.val = oneModeDilationUnitary (κ i) (hκ i) (lp.single 2 (m i) (1 : ℂ)))
    (hu : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ))) j
      (finiteModeCoordinateUnitary b u.val)) :
    finiteModeCoordinateUnitary b
      (annihilationOnRoot (b (Sum.inl i)) u) =
    finiteModeDilationUnitary κ hκ (modeBlockVector i ((fun l : {l : Fin M // l ≠ i} => m l),j)
      ((oneModeDilationUnitary (κ i) (hκ i)).symm (oneModeAnnihilationCoordinates c))) := by
  apply product_profile_unique
    (finiteMode_annihilation_product_profile b i _ j u c hc.symm hu)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    finiteModeDilation_modeBlock_profile κ hκ i m j
      ((oneModeDilationUnitary (κ i) (hκ i)).symm (oneModeAnnihilationCoordinates c))

/-- The field output has the same transformed-block identification. -/
theorem finiteMode_field_transformed_block
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (i : Fin M) (m : Fin M → ℕ) (j : K →₀ ℕ)
    (u : NumberRoot) (c : oneModeNumberDomain)
    (hc : c.val = oneModeDilationUnitary (κ i) (hκ i) (lp.single 2 (m i) (1 : ℂ)))
    (hu : HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ))) j
      (finiteModeCoordinateUnitary b u.val)) :
    finiteModeCoordinateUnitary b (field (b (Sum.inl i)) u) =
    finiteModeDilationUnitary κ hκ (modeBlockVector i ((fun l : {l : Fin M // l ≠ i} => m l),j)
      ((oneModeDilationUnitary (κ i) (hκ i)).symm (oneModeFieldCoordinates c))) := by
  apply product_profile_unique (finiteMode_field_product_profile b i _ j u c hc.symm hu)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    finiteModeDilation_modeBlock_profile κ hκ i m j
      ((oneModeDilationUnitary (κ i) (hκ i)).symm (oneModeFieldCoordinates c))

end Fock

end
