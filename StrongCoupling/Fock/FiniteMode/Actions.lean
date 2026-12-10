module

public import StrongCoupling.Analysis.Oscillator.FiniteMode.Blocks
public import StrongCoupling.Fock.FiniteMode.Coordinates
public import StrongCoupling.Fock.Occupation.PartialNumber

/-!
# Field coefficients on a selected block of modes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace Classical
namespace Fock
variable {K : Type*} {M : ℕ}

/-- Removing a selected particle changes no residual occupation. -/
theorem finiteModeOccupation_decrement_inl (m : Fin M → ℕ) (q : K →₀ ℕ) (i : Fin M) :
    (finiteModeOccupationEquiv M K).symm (m,q) - Finsupp.single (Sum.inl i) 1 =
      (finiteModeOccupationEquiv M K).symm (Function.update m i (m i - 1),q) := by
  apply Finsupp.ext
  intro k
  cases k with
  | inl l =>
    by_cases h : l = i
    · subst l
      simp [finiteModeOccupationEquiv_symm_inl]
    · simp [finiteModeOccupationEquiv_symm_inl, h]
  | inr l => simp [finiteModeOccupationEquiv_symm_inr]

/-- Exact annihilation coefficients on the entire number-form domain. -/
theorem finiteMode_annihilation_coefficient (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (i : Fin M) (m : Fin M → ℕ) (q : K →₀ ℕ) (u : NumberRoot) :
    finiteModeCoordinateUnitary b
      (annihilationOnRoot (b (Sum.inl i)) u) (m,q) =
      (Real.sqrt (m i + 1 : ℝ) : ℂ) *
        finiteModeCoordinateUnitary b u.val (Function.update m i (m i + 1),q) := by
  simp only [finiteModeCoordinateUnitary_apply, occupation_annihilation_number_coefficient,
    finiteModeOccupationEquiv_symm_inl, finiteModeOccupation_increment_inl]

/-- Exact creation coefficients, with the vacuum boundary made explicit. -/
theorem finiteMode_creation_coefficient (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (i : Fin M) (m : Fin M → ℕ) (q : K →₀ ℕ) (u : NumberRoot) :
    finiteModeCoordinateUnitary b
      (creationOnRoot (b (Sum.inl i)) u) (m,q) =
      if m i = 0 then 0 else (Real.sqrt (m i : ℝ) : ℂ) *
        finiteModeCoordinateUnitary b u.val (Function.update m i (m i - 1),q) := by
  simp only [finiteModeCoordinateUnitary_apply, occupation_creation_number_coefficient,
    finiteModeOccupationEquiv_symm_inl, finiteModeOccupation_decrement_inl]

/-- Exact field coefficients of the physical field on its full domain. -/
theorem finiteMode_field_coefficient (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (i : Fin M) (m : Fin M → ℕ) (q : K →₀ ℕ) (u : NumberRoot) :
    finiteModeCoordinateUnitary b (field (b (Sum.inl i)) u) (m,q) =
      (Real.sqrt (m i + 1 : ℝ) : ℂ) *
        finiteModeCoordinateUnitary b u.val (Function.update m i (m i + 1),q) +
      (if m i = 0 then 0 else (Real.sqrt (m i : ℝ) : ℂ) *
        finiteModeCoordinateUnitary b u.val (Function.update m i (m i - 1),q)) := by
  simp only [finiteModeCoordinateUnitary_apply, occupation_field_number_coefficient,
    finiteModeOccupationEquiv_symm_inl, finiteModeOccupation_increment_inl,
    finiteModeOccupation_decrement_inl]

/-- Mixed partial number in the joint coordinates. -/
theorem finiteMode_annihilation_pairing_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (i : Fin M) (u v : NumberRoot) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (p.1 i : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b u.val p) (finiteModeCoordinateUnitary b v.val p))
      (inner ℂ (annihilationOnRoot (b (Sum.inl i)) u)
        (annihilationOnRoot (b (Sum.inl i)) v)) := by
  have h := ((finiteModeOccupationEquiv M K).symm.hasSum_iff).mpr
    (occupation_annihilation_pairing_hasSum b (Sum.inl i) u v)
  convert h using 1
  funext p
  rcases p with ⟨m,q⟩
  simp only [Function.comp_def, finiteModeOccupationEquiv_symm_inl,
    finiteModeCoordinateUnitary_apply]

/-- Mixed total number in the joint coordinates, with no change of N. -/
theorem finiteMode_numberRoot_pairing_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (u v : NumberRoot) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      ((StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℕ) : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b u.val p) (finiteModeCoordinateUnitary b v.val p))
      (inner ℂ (numberPower (1/2) u) (numberPower (1/2) v)) := by
  have h := ((finiteModeOccupationEquiv M K).symm.hasSum_iff).mpr
    (occupation_numberRoot_pairing_hasSum b u v)
  convert h using 1
  funext p
  rcases p with ⟨m,q⟩
  simp only [Function.comp_def, finiteModeOccupation_particle_number,
    StrongCoupling.Oscillator.finiteModeNumber, finiteModeCoordinateUnitary_apply]

end Fock

end
