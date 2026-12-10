module

public import StrongCoupling.Hamiltonian.FiberIdentity
public import StrongCoupling.Fock.UnitaryField
public import StrongCoupling.Analysis.Riesz.Fourier

/-!
# The fiber form in phonon position variables

The kinetic term uses Fourier coordinates. Fields are evaluated against
inverse transforms of the ultraviolet cutoffs and then passed to the
singular limit in matrix elements. No position-space operator is needed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys Froehlich.Fiber Filter
open scoped InnerProductSpace Topology

namespace StrongCoupling.Hamiltonian

variable (α : ℝ) (hα : 0 < α)

theorem sectorDilation_tensorPower (n : ℕ) (f : Fock.OneParticleSpace) :
    Fock.sectorDilation α hα n (Fock.tensorPower n f) =
      Fock.tensorPower n (momentumDilation α hα f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := Fock.sectorDilation_creation α hα (momentumDilation_ae α hα f) n
      (Fock.tensorPower n f)
    rw [Fock.creationSector_tensorPower, map_smul, ih, Fock.creationSector_tensorPower] at he
    have hp : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hp.ne')) he

/-- The concrete momentum dilation really is the second quantization of the
one-particle dilation, including on the vacuum sector. -/
theorem dilation_eq_liftUnitary :
    Fock.dilation α hα = Fock.liftUnitary (momentumDilation α hα) := by
  let U := momentumDilation α hα
  have he : (Fock.dilation α hα).toContinuousLinearEquiv.toContinuousLinearMap =
      (Fock.liftUnitary U).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply Fock.exponential_ext
    intro f
    change Fock.dilation α hα (Fock.exponential f) = Fock.liftUnitary U (Fock.exponential f)
    rw [Fock.liftUnitary_exponential]
    apply lp.ext
    funext n
    simp only [Fock.dilation_apply, Fock.exponential_apply, Fock.exponentialSector, map_smul,
      sectorDilation_tensorPower, U]
  exact LinearIsometryEquiv.ext (fun u => DFunLike.congr_fun he u)

variable (P : Fock.Momentum)

/-- Same closed form, embedded by the inverse phonon Fourier transform. -/
def positionForm : CoerciveForm (EnergySpace (α • P)) Fock.Space :=
  (fiberForm α hα P).unitaryTransport Fock.fourier.symm

theorem positionForm_embedding (u : EnergySpace (α • P)) :
    (positionForm α hα P).embedding u =
      Fock.fourier.symm (energyEmbedding P (energyDilation α hα P u)) := by
  rw [positionForm, CoerciveForm.unitaryTransport_embedding, fiberForm_embedding]

theorem mem_positionForm_domain_iff (u : Fock.Space) :
    u ∈ (positionForm α hα P).domain ↔ u ∈ (Fock.numberPower (1 / 2)).domain ∧
      ∀ j : Fin 3, Fock.fourier u ∈ (Fock.momentum j).domain := by
  have h : u ∈ (positionForm α hα P).domain ↔ Fock.fourier u ∈ (fiberForm α hα P).domain := by
    rw [positionForm, CoerciveForm.unitaryTransport_domain]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (Fock.fourier.apply_symm_apply v).symm ▸ hv
    · exact fun hu => ⟨_, hu, Fock.fourier.symm_apply_apply u⟩
  rw [h, mem_fiberForm_domain_iff, Fock.fourier, Fock.liftUnitary_mem_numberPower_iff]

theorem positionForm_level (n : ℕ) :
    MinMax.embeddedValue (positionForm α hα P) n = fiberLevel α hα P n :=
  MinMax.embeddedValue_unitaryTransport _ _ _

/-- Spatial smearing for the library's sharp momentum cutoff. -/
def positionCutoff (Λ : ℝ) : Fock.OneParticleSpace :=
  (MathPhys.L2.physicalFourier Fock.Momentum ℂ).symm
    (Froehlich.Signed.cutoffL2 fourierConstant Λ)

/-- Energy coordinates in the square-root number domain, now spatial. -/
def positionInput (u : EnergySpace P) : Fock.NumberRoot :=
  Fock.liftUnitaryRoot (MathPhys.L2.physicalFourier Fock.Momentum ℂ).symm (numberInput P u)

theorem positionInput_val (u : EnergySpace P) :
    (positionInput P u : Fock.Space) = Fock.fourier.symm (energyEmbedding P u) := by
  rw [Fock.fourier, Fock.liftUnitary_symm]
  rfl

theorem positionCutoff_pairing (Λ : ℝ) (u v : EnergySpace P) :
    ⟪(positionInput P u : Fock.Space), Fock.field (positionCutoff Λ) (positionInput P v)⟫_ℂ =
      Froehlich.Signed.Fiber.cutoffInteraction fourierConstant Λ P u v := by
  rw [positionInput, positionInput, positionCutoff, Fock.liftUnitaryRoot_coe,
    ← Fock.liftUnitary_field, LinearIsometryEquiv.inner_map_map,
    Froehlich.Signed.Fiber.cutoffInteraction, Fock.KineticEnergy.fieldForm_apply]
  rfl

/-- The spatial field converges as a form on energy vectors. -/
theorem positionCutoff_pairing_tendsto (u v : EnergySpace P) :
    Tendsto (fun Λ => ⟪(positionInput P u : Fock.Space),
      Fock.field (positionCutoff Λ) (positionInput P v)⟫_ℂ) atTop
      (𝓝 (Froehlich.Signed.Fiber.interaction fourierConstant P u v)) := by
  simp only [positionCutoff_pairing]
  exact Froehlich.Signed.Fiber.cutoffInteraction_tendsto _ _ _ _

/-- Independent check of the normalization from the heat-regularized spatial
kernel. This pointwise limit is distinct from the matrix-element limit above. -/
theorem riesz_fourier_limit {p : Fock.Momentum} (hp : p ≠ 0) :
    Tendsto (fun n : ℕ => MathPhys.L2.fourierIntegral
      (fun x => (Analysis.Riesz.cutoffKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) x : ℂ)) p)
      atTop (𝓝 (Froehlich.Signed.formFactor fourierConstant p : ℂ)) := by
  rw [Froehlich.Signed.formFactor, fourierConstant_eq]
  exact Analysis.Riesz.tendsto_fourierIntegral_cutoffKernel_explicit hp

end StrongCoupling.Hamiltonian
