module

public import StrongCoupling.Analysis.Oscillator.FiniteMode.Dilation
public import StrongCoupling.Fock.Occupation.Complement
public import StrongCoupling.Fock.Quadratic.Domain

/-!
# Product coordinates and the physical dilation of finitely many modes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Fock

variable {K : Type*} {M : ℕ}

/-- Joint occupation coordinates, on the Fock carrier. -/
def finiteModeCoordinateUnitary (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) :
    Space ≃ₗᵢ[ℂ] StrongCoupling.Oscillator.FiniteModeCoordinates M (K →₀ ℕ) :=
  (occupationFockHilbertBasis b).repr.trans
    (StrongCoupling.Oscillator.relabelCoordinates (finiteModeOccupationEquiv M K))

@[simp] theorem finiteModeCoordinateUnitary_apply (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (u : Space) (p : (Fin M → ℕ) × (K →₀ ℕ)) :
    finiteModeCoordinateUnitary b u p =
      (occupationFockHilbertBasis b).repr u ((finiteModeOccupationEquiv M K).symm p) := rfl

private theorem finiteMode_number_term (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (u : Space) (p : (Fin M → ℕ) × (K →₀ ℕ)) :
    (StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℝ) *
      ‖finiteModeCoordinateUnitary b u p‖ ^ 2 =
    ((((finiteModeOccupationEquiv M K).symm p).sum (fun _ n => n) : ℕ) : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u ((finiteModeOccupationEquiv M K).symm p)‖ ^ 2 := by
  rw [finiteModeCoordinateUnitary_apply]
  congr 1
  exact congrArg (fun n : ℕ => (n : ℝ))
    (finiteModeOccupation_particle_number p.1 p.2).symm

/-- The joint coefficient domain is exactly the unscaled N-half domain. -/
theorem finiteModeCoordinateUnitary_number_domain (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (u : Space) :
    u ∈ (numberPower (1/2)).domain ↔
      StrongCoupling.Oscillator.HasFiniteTotalNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n))
        (finiteModeCoordinateUnitary b u) := by
  rw [numberRoot_domain_occupation_iff b]
  unfold StrongCoupling.Oscillator.HasFiniteTotalNumber
  simp_rw [finiteMode_number_term]
  change Summable (fun m : Fin M ⊕ K →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u m‖ ^ 2) ↔
    Summable ((fun m : Fin M ⊕ K →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u m‖ ^ 2) ∘ (finiteModeOccupationEquiv M K).symm)
  exact ((finiteModeOccupationEquiv M K).symm.summable_iff
    (f := fun m : Fin M ⊕ K →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u m‖ ^ 2)).symm

/-- The number form has its operator value in joint coordinates. -/
theorem finiteModeCoordinateUnitary_number_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (u : NumberRoot) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      (StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℝ) *
        ‖finiteModeCoordinateUnitary b u.val p‖ ^ 2)
      (‖numberPower (1/2) u‖ ^ 2) := by
  simp_rw [finiteMode_number_term]
  change HasSum ((fun m : Fin M ⊕ K →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℝ) *
    ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2) ∘ (finiteModeOccupationEquiv M K).symm) _
  exact ((finiteModeOccupationEquiv M K).symm.hasSum_iff).mpr (occupationNumberHalf_hasSum b u)

/-- Exact number-graph squared norm, without rescaling N. -/
theorem finiteModeCoordinateUnitary_number_norm (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (u : NumberRoot) :
    StrongCoupling.Oscillator.finiteModeNumberGraphNormSq
      (fun q : K →₀ ℕ => q.sum (fun _ n => n)) (finiteModeCoordinateUnitary b u.val) =
      ‖u.val‖ ^ 2 + ‖numberPower (1/2) u‖ ^ 2 := by
  unfold StrongCoupling.Oscillator.finiteModeNumberGraphNormSq
  rw [LinearIsometryEquiv.norm_map, (finiteModeCoordinateUnitary_number_hasSum b u).tsum_eq]

/-- The finite squeezing unitary on the physical Fock space. -/
def finiteModePhysicalDilation (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) : Space ≃ₗᵢ[ℂ] Space :=
  (finiteModeCoordinateUnitary b).trans
    ((StrongCoupling.Oscillator.finiteModeDilationUnitary κ hκ).trans (finiteModeCoordinateUnitary b).symm)

theorem finiteModePhysicalDilation_coordinates (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : Space) :
    finiteModeCoordinateUnitary b (finiteModePhysicalDilation b κ hκ u) =
      StrongCoupling.Oscillator.finiteModeDilationUnitary κ hκ (finiteModeCoordinateUnitary b u) := by
  simp only [finiteModePhysicalDilation, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Bijective preservation of the unscaled square-root number domain. -/
theorem finiteModePhysicalDilation_number_domain (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : Space) :
    finiteModePhysicalDilation b κ hκ u ∈ (numberPower (1/2)).domain ↔
      u ∈ (numberPower (1/2)).domain := by
  rw [finiteModeCoordinateUnitary_number_domain b, finiteModePhysicalDilation_coordinates,
    StrongCoupling.Oscillator.finiteModeDilation_mem_number_iff, ← finiteModeCoordinateUnitary_number_domain b]

/-- Domain input to the number operator. -/
def finiteModePhysicalDilationNumberInput (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : NumberRoot) :
    NumberRoot :=
  ⟨finiteModePhysicalDilation b κ hκ u.val,
    (finiteModePhysicalDilation_number_domain b κ hκ u.val).mpr u.property⟩

theorem finiteModePhysicalDilation_number_bound (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : NumberRoot) :
    ‖finiteModePhysicalDilation b κ hκ u.val‖ ^ 2 +
      ‖numberPower (1/2) (finiteModePhysicalDilationNumberInput b κ hκ u)‖ ^ 2 ≤
      (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹)) *
        (‖u.val‖ ^ 2 + ‖numberPower (1/2) u‖ ^ 2) := by
  have h := (StrongCoupling.Oscillator.finiteModeDilation_number_bounds
    (fun q : K →₀ ℕ => q.sum (fun _ n => n)) κ hκ (finiteModeCoordinateUnitary b u.val)
      ((finiteModeCoordinateUnitary_number_domain b u.val).mp u.property)).1.2
  have hn := finiteModeCoordinateUnitary_number_norm b (finiteModePhysicalDilationNumberInput b κ hκ u)
  change StrongCoupling.Oscillator.finiteModeNumberGraphNormSq
    (fun q : K →₀ ℕ => q.sum (fun _ n => n))
      (finiteModeCoordinateUnitary b (finiteModePhysicalDilation b κ hκ u.val)) =
    ‖finiteModePhysicalDilation b κ hκ u.val‖ ^ 2 +
      ‖numberPower (1/2) (finiteModePhysicalDilationNumberInput b κ hκ u)‖ ^ 2 at hn
  rw [← finiteModePhysicalDilation_coordinates b κ hκ u.val, hn,
    finiteModeCoordinateUnitary_number_norm b u] at h
  exact h

/-- The physical inverse has the inverse coordinate action. -/
theorem finiteModePhysicalInverseDilation_coordinates (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : Space) :
    finiteModeCoordinateUnitary b ((finiteModePhysicalDilation b κ hκ).symm u) =
      (StrongCoupling.Oscillator.finiteModeDilationUnitary κ hκ).symm (finiteModeCoordinateUnitary b u) := by
  apply (StrongCoupling.Oscillator.finiteModeDilationUnitary κ hκ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := finiteModePhysicalDilation_coordinates b κ hκ ((finiteModePhysicalDilation b κ hκ).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

def finiteModePhysicalInverseNumberInput (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : NumberRoot) :
    NumberRoot :=
  ⟨(finiteModePhysicalDilation b κ hκ).symm u.val, by
    apply (finiteModePhysicalDilation_number_domain b κ hκ _).mp
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact u.property⟩

/-- The same product constant bounds the number graph of the physical inverse. -/
theorem finiteModePhysicalInverseDilation_number_bound (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : NumberRoot) :
    ‖(finiteModePhysicalDilation b κ hκ).symm u.val‖ ^ 2 +
      ‖numberPower (1/2) (finiteModePhysicalInverseNumberInput b κ hκ u)‖ ^ 2 ≤
      (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹)) *
        (‖u.val‖ ^ 2 + ‖numberPower (1/2) u‖ ^ 2) := by
  have h := (StrongCoupling.Oscillator.finiteModeDilation_number_bounds
    (fun q : K →₀ ℕ => q.sum (fun _ n => n)) κ hκ (finiteModeCoordinateUnitary b u.val)
      ((finiteModeCoordinateUnitary_number_domain b u.val).mp u.property)).2.2
  have hn := finiteModeCoordinateUnitary_number_norm b (finiteModePhysicalInverseNumberInput b κ hκ u)
  change StrongCoupling.Oscillator.finiteModeNumberGraphNormSq
    (fun q : K →₀ ℕ => q.sum (fun _ n => n))
      (finiteModeCoordinateUnitary b ((finiteModePhysicalDilation b κ hκ).symm u.val)) =
    ‖(finiteModePhysicalDilation b κ hκ).symm u.val‖ ^ 2 +
      ‖numberPower (1/2) (finiteModePhysicalInverseNumberInput b κ hκ u)‖ ^ 2 at hn
  rw [← finiteModePhysicalInverseDilation_coordinates b κ hκ u.val, hn,
    finiteModeCoordinateUnitary_number_norm b u] at h
  exact h

end Fock

end
