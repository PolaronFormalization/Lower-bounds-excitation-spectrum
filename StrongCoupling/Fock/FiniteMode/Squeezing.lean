module

public import StrongCoupling.Fock.FiniteMode.Diagonal

/-!
# Finite squeezing on the complete form domain
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace Classical
open StrongCoupling.Oscillator
namespace Fock
variable {K : Type*} {M : ℕ}

/-- A squeezed occupation vector in the full number domain. -/
def finiteModeDilationOccupationInput (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (x : Fin M ⊕ K →₀ ℕ) :
    NumberRoot :=
  numberInput (finiteModeDilationGraphMap b κ hκ (occupationNumberGraphVector b x))

theorem finiteModeDilationOccupationInput_val (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (x : Fin M ⊕ K →₀ ℕ) :
    (finiteModeDilationOccupationInput b κ hκ x).val =
      finiteModePhysicalDilation b κ hκ (occupationFockVector b x) := by
  change numberEmbedding
    (finiteModeDilationGraphLinear b κ hκ (occupationNumberGraphVector b x)) = _
  rw [finiteModeDilationGraph_embedding, numberEmbedding_occupationNumberGraphVector]

theorem finiteModeDilationOccupationInput_profile (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (x : Fin M ⊕ K →₀ ℕ) :
    HasModeProductCoefficients
      (fun l => oneModeDilationUnitary (κ l) (hκ l)
        (lp.single 2 ((finiteModeOccupationEquiv M K x).1 l) (1 : ℂ)))
      (finiteModeOccupationEquiv M K x).2
      (finiteModeCoordinateUnitary b (finiteModeDilationOccupationInput b κ hκ x).val) := by
  rw [finiteModeDilationOccupationInput_val]
  have h := finiteModePhysicalDilation_occupation_profile b κ hκ
    (finiteModeOccupationEquiv M K x).1 (finiteModeOccupationEquiv M K x).2
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

/-- The complete finite-occupation matrix on the physical graph. -/
theorem finiteModeQuadraticPairing_dilated_occupation
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (x y : Fin M ⊕ K →₀ ℕ) :
    finiteModeQuadraticPairing b κ
      (finiteModeDilationGraphMap b κ hκ (occupationNumberGraphVector b x))
      (finiteModeDilationGraphMap b κ hκ (occupationNumberGraphVector b y)) =
    (finiteModeDiagonalWeight κ (finiteModeOccupationEquiv M K x) : ℂ) *
      inner ℂ (occupationFockVector b x) (occupationFockVector b y) := by
  have h := finiteMode_dilated_profile_pairing b κ hκ
    (finiteModeOccupationEquiv M K x).1 (finiteModeOccupationEquiv M K y).1
    (finiteModeOccupationEquiv M K x).2 (finiteModeOccupationEquiv M K y).2
    (finiteModeDilationOccupationInput b κ hκ x) (finiteModeDilationOccupationInput b κ hκ y)
    (finiteModeDilationOccupationInput_profile b κ hκ x)
    (finiteModeDilationOccupationInput_profile b κ hκ y)
  have hi : inner ℂ (finiteModeDilationOccupationInput b κ hκ x).val
      (finiteModeDilationOccupationInput b κ hκ y).val =
      inner ℂ (occupationFockVector b x) (occupationFockVector b y) := by
    rw [finiteModeDilationOccupationInput_val, finiteModeDilationOccupationInput_val,
      LinearIsometryEquiv.inner_map_map]
  rw [hi] at h
  rw [finiteModeQuadraticPairing_apply]
  exact h

private def pulledBackFiniteModePairing (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) : Form Space :=
  ((finiteModeQuadraticPairing b κ).comp (finiteModeDilationGraphMap b κ hκ).toLinearMap).compl₂
    (finiteModeDilationGraphMap b κ hκ).toLinearMap

private theorem pulledBackFiniteModePairing_apply (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u v : Space) :
    pulledBackFiniteModePairing b κ hκ u v =
      finiteModeQuadraticPairing b κ (finiteModeDilationGraphMap b κ hκ u)
        (finiteModeDilationGraphMap b κ hκ v) := rfl

private theorem pulledBackFiniteModePairing_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) :
    Continuous (fun p : Space × Space =>
      pulledBackFiniteModePairing b κ hκ p.1 p.2) := by
  simp only [pulledBackFiniteModePairing_apply, finiteModeQuadraticPairing_apply]
  fun_prop

private theorem pulledBackFiniteModePairing_occupation (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (x y : Fin M ⊕ K →₀ ℕ) :
    pulledBackFiniteModePairing b κ hκ (occupationNumberGraphVector b x) (occupationNumberGraphVector b y) =
      finiteModeDiagonalPairing b κ (occupationNumberGraphVector b x) (occupationNumberGraphVector b y) := by
  rw [pulledBackFiniteModePairing_apply, finiteModeQuadraticPairing_dilated_occupation]
  have h := finiteModeDiagonalPairing_occupation_row b κ
    (finiteModeOccupationEquiv M K x).1 (finiteModeOccupationEquiv M K x).2
    (occupationNumberGraphVector b y)
  have he : (finiteModeOccupationEquiv M K).symm
      ((finiteModeOccupationEquiv M K x).1, (finiteModeOccupationEquiv M K x).2) = x :=
    (finiteModeOccupationEquiv M K).symm_apply_apply x
  rw [he, numberEmbedding_occupationNumberGraphVector] at h
  exact h.symm

private theorem pairing_continuous_right (F : Space → Space → ℂ)
    (hF : Continuous (fun p : Space × Space => F p.1 p.2))
    (u : Space) : Continuous (fun v => F u v) :=
  hF.comp (continuous_const.prodMk continuous_id)

private theorem pairing_continuous_left (F : Space → Space → ℂ)
    (hF : Continuous (fun p : Space × Space => F p.1 p.2))
    (v : Space) : Continuous (fun u => F u v) :=
  hF.comp (continuous_id.prodMk continuous_const)

private theorem pulledBackFiniteModePairing_occupation_row
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (x : Fin M ⊕ K →₀ ℕ) (v : Space) :
    pulledBackFiniteModePairing b κ hκ (occupationNumberGraphVector b x) v =
      finiteModeDiagonalPairing b κ (occupationNumberGraphVector b x) v := by
  have hcore : Set.EqOn (pulledBackFiniteModePairing b κ hκ (occupationNumberGraphVector b x))
      (finiteModeDiagonalPairing b κ (occupationNumberGraphVector b x))
      (Set.range (occupationNumberGraphVector b)) := by
    rintro _ ⟨y,rfl⟩
    exact pulledBackFiniteModePairing_occupation b κ hκ x y
  have hspan := LinearMap.eqOn_span' hcore
  have hcB := pairing_continuous_right (fun u v => pulledBackFiniteModePairing b κ hκ u v)
    (pulledBackFiniteModePairing_continuous b κ hκ) (occupationNumberGraphVector b x)
  have hcD := pairing_continuous_right (fun u v => finiteModeDiagonalPairing b κ u v)
    (finiteModeDiagonalPairing_continuous b κ) (occupationNumberGraphVector b x)
  have hclosure := hspan.closure hcB hcD
  exact hclosure ((occupationNumberGraph_span_dense b) v)

/-- The full finite-product mixed identity on the complete number graph.
The finite occupation calculation extends by its dense graph core. -/
theorem finiteModeDilation_pairing (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u v : Space) :
    finiteModeQuadraticPairing b κ (finiteModeDilationGraphMap b κ hκ u)
      (finiteModeDilationGraphMap b κ hκ v) = finiteModeDiagonalPairing b κ u v := by
  rw [← pulledBackFiniteModePairing_apply]
  let B := pulledBackFiniteModePairing b κ hκ
  let D := finiteModeDiagonalPairing b κ
  let S : Set Space := Set.range (occupationNumberGraphVector b)
  change B u v = D u v
  have hcore : Set.EqOn B D S := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.ext
    intro z
    exact pulledBackFiniteModePairing_occupation_row b κ hκ x z
  have hspan := LinearMap.eqOn_span' hcore
  have hrow : Set.EqOn (fun w => B w v) (fun w => D w v) (Submodule.span ℂ S) := by
    intro w hw
    exact congrArg (fun L : Space →ₗ[ℂ] ℂ => L v) (hspan hw)
  have hcB := pairing_continuous_left (fun u v => B u v)
    (pulledBackFiniteModePairing_continuous b κ hκ) v
  have hcD := pairing_continuous_left (fun u v => D u v)
    (finiteModeDiagonalPairing_continuous b κ) v
  have hclosure := hrow.closure hcB hcD
  exact hclosure ((occupationNumberGraph_span_dense b) u)

/-- The exact finite squeezing identity on the entire form domain. -/
theorem finiteModeDilation_energy (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : Space) :
    finiteModeQuadraticEnergy b κ (finiteModeDilationGraphMap b κ hκ u) =
      finiteModeDiagonalEnergy b κ u := by
  have h := finiteModeDilation_pairing b κ hκ u u
  rw [finiteModeQuadraticPairing_self, finiteModeDiagonalPairing_self] at h
  exact Complex.ofReal_injective h

/-- The diagonal weights sum to the transformed finite
quadratic energy and squeezed vectors may have infinite occupation support. -/
theorem finiteModeDilation_energy_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : Space) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => finiteModeDiagonalWeight κ p *
      ‖finiteModeCoordinateUnitary b (numberEmbedding u) p‖ ^ 2)
      (finiteModeQuadraticEnergy b κ (finiteModeDilationGraphMap b κ hκ u)) := by
  rw [finiteModeDilation_energy]
  exact finiteModeDiagonalEnergy_hasSum b κ u

/-- The empty physical squeezing product is the identity on the Fock space. -/
@[simp] theorem finiteModePhysicalDilation_zero (b : HilbertBasis (Fin 0 ⊕ K) ℂ OneParticleSpace)
    (κ : Fin 0 → ℝ) (hκ : ∀ i, κ i < 1) :
    finiteModePhysicalDilation b κ hκ = LinearIsometryEquiv.refl ℂ Space := by
  apply LinearIsometryEquiv.ext
  intro u
  change (finiteModeCoordinateUnitary b).symm
    (finiteModeDilationUnitary κ hκ (finiteModeCoordinateUnitary b u)) = u
  rw [finiteModeDilationUnitary_zero]
  exact (finiteModeCoordinateUnitary b).symm_apply_apply u

end Fock

end
