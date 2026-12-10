import StrongCoupling.Spatial.Coordinates.Fourier
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation

/-!
# Comparison of the singular interaction coefficients

We identify the spatial annihilation operators and the sharp cutoff
smearing with those of PolaronLibrary before taking the limit of the
diagonal pairings.
-/

set_option autoImplicit false

open Spatial.Bosons Spatial.Operators MeasureTheory Filter StrongCoupling.Hamiltonian
open scoped InnerProductSpace Topology

namespace Spatial.Coordinates

theorem cutoffL2_eq (g Λ : ℝ) (hΛ : 0 < Λ) :
    SpatialInteraction.cutoffFormFactorL2 g Λ hΛ = Froehlich.Signed.cutoffL2 g Λ := by
  apply Lp.ext
  exact (SpatialInteraction.cutoffFormFactorL2_ae g Λ hΛ).trans
    (Froehlich.Signed.cutoffL2_ae g Λ).symm

local notation "cv" => Spatial.Analysis.dilationAmplitude (2 * Real.pi)

/-- Inverse Fourier transformation yields the position-space cutoff. -/
theorem positionCutoff_eq (ℓ : PositiveCutoff) :
    physicalInverseNormCutoffSmearing cv ℓ.val ℓ.property = positionCutoff ℓ.val := by
  rw [physicalInverseNormCutoffSmearing, physicalFourier_eq, cutoffL2_eq, positionCutoff,
    fourierConstant_eq]
  rfl

theorem annihilationSector_eq (f : OneBoson) (n : ℕ) :
    sectorAnnihilation ordinarySectorKernel (ordinaryKernel f) n = Fock.annihilationSector f n := by
  exact ContinuousLinearMap.ext (annihilationSector_apply f n)

theorem annihilation_eq (f : OneBoson) (u : (ordinaryAnnihilation f).domain)
    (v : Fock.NumberRoot) (h : u.val = v.val) :
    ordinaryAnnihilation f u = Fock.annihilationOnRoot f v := by
  apply lp.ext
  funext n
  rw [ordinaryAnnihilation_apply, Fock.annihilationOnRoot_apply, annihilationSector_eq, h]
  rfl

theorem field_diagonal (f : OneBoson) (u : (ordinaryAnnihilation f).domain)
    (v : Fock.NumberRoot) (h : u.val = v.val) :
    2 * (⟪u.val, ordinaryAnnihilation f u⟫_ℂ).re =
      (⟪v.val, Fock.field f v⟫_ℂ).re := by
  rw [annihilation_eq f u v h, h, Fock.field_apply, inner_add_right,
    ← Fock.annihilationOnRoot_pairing, ← inner_conj_symm, Complex.add_re,
    Complex.conj_re, two_mul]
  rfl

/-- On the number graph, the real part of the annihilation pairing
converges to half the interaction form in the library energy space. -/
theorem annihilation_pairing_tendsto (α : ℝ) (u : PhononNumberFormGraph)
    (v : Froehlich.Fiber.EnergySpace 0)
    (hv : Fock.fourier (numberDomainEmbedding (1 / 2) (by norm_num) u) =
      Froehlich.Fiber.energyEmbedding 0 v) :
    Tendsto (fun ℓ : PositiveCutoff =>
      2 * (((α⁻¹ : ℝ) : ℂ) * ⟪numberDomainEmbedding (1 / 2) (by norm_num) u,
        ordinaryAnnihilationHalfMap (positionCutoff ℓ.val) u⟫_ℂ).re) atTop
      (𝓝 (α⁻¹ * (Froehlich.Signed.Fiber.interaction fourierConstant 0).diagonal v)) := by
  have hco : Tendsto (fun ℓ : PositiveCutoff => ℓ.val) atTop atTop := by
    change Filter.map (fun ℓ : Set.Ioi (0 : ℝ) => (ℓ : ℝ)) atTop ≤ atTop
    rw [map_val_Ioi_atTop]
  have hu : numberDomainEmbedding (1 / 2) (by norm_num) u = (positionInput 0 v).val := by
    rw [positionInput_val, ← hv]
    exact (Fock.fourier.symm_apply_apply _).symm
  have ht := ((Complex.continuous_re.tendsto _).comp
    ((positionCutoff_pairing_tendsto 0 v v).comp hco)).const_mul α⁻¹
  refine ht.congr' (Eventually.of_forall (fun ℓ => ?_))
  have hf := field_diagonal (positionCutoff ℓ.val)
    (ordinaryAnnihilationRootInput _ (numberHalfWeightedInput u)) (positionInput 0 v) hu
  dsimp only [Function.comp_apply]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_left_comm (2 : ℝ), ordinaryAnnihilationHalfMap_apply]
  exact congrArg (α⁻¹ * ·) hf.symm

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α)

/-- Passage from the weighted limit to the ordinary field on
any graph vector where the cutoff annihilations agree. -/
theorem interaction_graph_eq
    (m : ∀ n, Spatial.Bosons.Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ k ∂sectorMeasure (n + 1), ‖m n k‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) k,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) k) = m n k)
    (hinv : ∀ n a k, m n (configurationShift (n + 1) a k) = m n k)
    (U : AlphaMomentumNumberGraph b α)
    (ha : ∀ g, configurationWeightedAnnihilationHalfMap m hm hr hb hp g
      (alphaFiberNumberMap b α hα U) =
        ordinaryAnnihilationHalfMap g (alphaFiberNumberMap b α hα U))
    (v : Froehlich.Fiber.EnergySpace 0)
    (hv : Fock.fourier (alphaFiberAmbient b α U) = Froehlich.Fiber.energyEmbedding 0 v) :
    2 * (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα cv U U).re =
      α⁻¹ * (Froehlich.Signed.Fiber.interaction fourierConstant 0).diagonal v := by
  have he : numberDomainEmbedding (1 / 2) (by norm_num) (alphaFiberNumberMap b α hα U) =
      alphaFiberAmbient b α U :=
    alphaFiberNumberLinear_embedding b α (by linarith) U
  have hu : Fock.fourier
      (numberDomainEmbedding (1 / 2) (by norm_num) (alphaFiberNumberMap b α hα U)) =
        Froehlich.Fiber.energyEmbedding 0 v := by
    rw [he]
    exact hv
  have h := ((Spatial.Analysis.boundedFormEvaluation_continuous U U).tendsto _).comp
    (weightedFiberSingularAnnihilationForm_tendsto m hm hr hb hp b hinv α hα cv)
  have ht := ((Complex.continuous_re.tendsto _).comp h).const_mul 2
  refine tendsto_nhds_unique (ht.congr' ?_)
    (annihilation_pairing_tendsto α (alphaFiberNumberMap b α hα U) v hu)
  filter_upwards with ℓ
  dsimp only [Function.comp_apply, weightedFiberCutoffForm]
  rw [weightedFiberAnnihilationForm_apply, positionCutoff_eq, ha, he]

local notation "S" => weightedFiberSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
  unitConfigurationWeight_permutation b unitConfigurationWeight_covariance α hα cv

/-- The singular weighted form on the joint graph has the field coefficient
`α⁻¹`. The factor two comes from taking the Hermitian part of annihilation. -/
theorem interaction_eq (u : (jointMomentumNumber b).domain)
    (v : Froehlich.Fiber.EnergySpace 0)
    (hv : Fock.fourier u.val = Froehlich.Fiber.energyEmbedding 0 v) :
    2 * (S (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα u)).re =
      α⁻¹ * (Froehlich.Signed.Fiber.interaction fourierConstant 0).diagonal v := by
  refine interaction_graph_eq b α hα unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    unitConfigurationWeight_covariance (fiberPhysicalGraphLift b α hα u) (fun g => ?_) v ?_
  · rw [unitConfigurationAnnihilationHalfMap_apply, ordinaryAnnihilationHalfMap_apply]
  · rw [fiberPhysicalGraphLift_ambient]
    exact hv

end Spatial.Coordinates
