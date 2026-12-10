import ExcitationLowerBound.Coherent.Ordering.CoherentWeightedElectronForms
import ExcitationLowerBound.Coherent.Ordering.ElectronEmpiricalCompression
import ExcitationLowerBound.Coherent.Ordering.PhysicalObservableMatrixContinuity
import ExcitationLowerBound.Coherent.Ordering.PhysicalObservableOrdering
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Coherent.FiniteModeComplementNumberResolution
import StrongCoupling.Spatial.Fourier.TensorUnitaries

/-!
# Electron Unitary Number Graph
-/

section

/-! Localization average of the original physical observable ordering error,
using the fixed coherent law and the original localization mass resolution. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- Actual coherent-minus-quantum ordering error in the original moving frame. -/
def localizedPhysicalOrderingError
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3) : ℂ :=
  ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ,
    (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
      (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2:ℂ)) -
    retainedExtractionElectronPairing b α N (physicalFrameKernelOperator b y F hF hbound)
      (inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y)

theorem localizedPhysicalOrderingError_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    ‖localizedPhysicalOrderingError b L α N F hF hbound G y‖ ≤
      coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) *
        ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 := by
  exact physicalFrame_retainedExtraction_localized_ordering_bound b L α C D N hα hC hN hD
    F hF A hA hbound G hG y

/-- Measurability uses only finite retained matrices, not norm continuity of
an infinite-dimensional frame unitary. -/
theorem aestronglyMeasurable_localizedPhysicalOrderingError
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    AEStronglyMeasurable (localizedPhysicalOrderingError b L α N F hF hbound G)
      (volume : Measure Spatial.EuclideanSpace3) := by
  let H (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℂ :=
    (fieldDensityPolynomial F (coherentClassicalField b p):ℂ) *
      (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2:ℂ)
  have hc : Continuous H :=
    (Complex.continuous_ofReal.comp ((continuous_fieldDensityPolynomial F hF hbound).comp
      (continuous_coherentClassicalField b))).mul
      ((Complex.continuous_ofReal.comp (continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).norm).pow 2)
  have hi : AEStronglyMeasurable (fun y : Spatial.EuclideanSpace3 => ∫ z : Fin d → ℂ, H (y,z)) volume :=
    hc.aestronglyMeasurable.integral_prod_right'
  have hq := (continuous_localizedPhysicalRetainedPairing b L α N F hF hbound G).aestronglyMeasurable
    (μ := (volume : Measure Spatial.EuclideanSpace3))
  exact (hi.const_mul ((α^2/Real.pi)^d:ℂ)).sub hq

/-- The full averaged source ordering error, for the same original localized
coherent sections, is K*d/alpha² times the original total mass. -/
theorem localizedPhysicalOrderingError_integral_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C D : ℝ) (N : ℕ)
    (hL : 0 < L) (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable (localizedPhysicalOrderingError b L α N F hF hbound G) ∧
      (∫ y : Spatial.EuclideanSpace3, ‖localizedPhysicalOrderingError b L α N F hF hbound G y‖) ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) * ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  let K := coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2)
  have hm := electronLocalization_mass_resolution L hL (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have hb (y : Spatial.EuclideanSpace3) : ‖localizedPhysicalOrderingError b L α N F hF hbound G y‖ ≤
      K*‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 :=
    localizedPhysicalOrderingError_bound b L α C D N hα hC hN hD F hF A hA hbound G hG y
  have hi : Integrable (localizedPhysicalOrderingError b L α N F hF hbound G) :=
    (hm.1.const_mul K).mono'
      (aestronglyMeasurable_localizedPhysicalOrderingError b L α N F hF hbound G hG)
      (Eventually.of_forall hb)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y : Spatial.EuclideanSpace3, K*‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 :=
      integral_mono_ae hi.norm (hm.1.const_mul K) (Eventually.of_forall hb)
    _ = _ := by rw [integral_const_mul,hm.2]

/-- The error's quantum term is EXACTLY the literal physical M_F extraction
pairing in the original physical localized state, by proved frame cancellation. -/
theorem localizedPhysicalOrderingError_eq_physical_kernel
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    let c := unitaryImageBasis b (physicalObservableFrame y)
    let V := (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
    let p := (finiteCutoffRetainedExtraction c α k N).compLpL 2 volume V
    localizedPhysicalOrderingError b L α N F hF hbound G y =
      ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ,
        (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
          (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2:ℂ)) -
        ⟪p,(finiteExtractionKernelMultiplier F hF A hbound N).compLpL 2 volume p⟫_ℂ := by
  have hc := inverseFrameLocalizedElectronState_cutoff b L N _ hG y
  dsimp only
  unfold localizedPhysicalOrderingError
  rw [retainedExtractionElectronPairing_physical_kernel b y α N F hF A hbound _ hc,
    physicalFrameElectronState_inverseFrame]

end Spatial.Analysis

end
end

section

/-! Exact physical-kernel expectation in the ALREADY defined coherent field
law, with complex ordering conventions and original normalization unchanged. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

def localizedCoherentKernelIntegral
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (F : Coordinates k → ℝ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3) : ℂ :=
  ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ,
    (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
      (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2:ℂ))

theorem localizedCoherentKernelIntegral_re
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (F : Coordinates k → ℝ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3) :
    (localizedCoherentKernelIntegral b L α F G y).re =
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
        fieldDensityPolynomial F (coherentClassicalField b (y,z)) *
          ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) := by
  unfold localizedCoherentKernelIntegral
  have he : (fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2:ℂ)) =
      (fun z => ((fieldDensityPolynomial F (coherentClassicalField b (y,z)) *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2:ℝ):ℂ)) := by
    funext z
    rw [Complex.ofReal_mul,Complex.ofReal_pow]
  have hC : ((α^2/Real.pi)^d:ℂ) = (((α^2/Real.pi)^d:ℝ):ℂ) := by
    simp only [Complex.ofReal_pow,Complex.ofReal_div]
  rw [he,integral_complex_ofReal,hC,←Complex.ofReal_mul,Complex.ofReal_re]

private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

/-- exact observable expectation in the fixed original field law; the law
and state were chosen before F, which retains all its diagonal values. -/
theorem localizedCoherentKernelIntegral_law_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable (fun y : Spatial.EuclideanSpace3 => (localizedCoherentKernelIntegral b L α F G y).re) ∧
    (∫ y : Spatial.EuclideanSpace3, (localizedCoherentKernelIntegral b L α F G y).re) =
      ∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f
        ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
  have hj := unshiftedLocalizedCoherentSection_joint_kernel_integrable b L α hL hα N F hF A hA hbound G hG
  have hl := localizedCoherentFieldLaw_integral b L α N G hG (fieldDensityPolynomial F)
    (measurable_fieldDensityPolynomial F hF hbound)
  rw [integral_prod _ hj] at hl
  refine ⟨?_,?_⟩
  · simpa only [localizedCoherentKernelIntegral_re] using hj.integral_prod_left.const_mul ((α^2/Real.pi)^d)
  · simp only [localizedCoherentKernelIntegral_re]
    rw [integral_const_mul]
    exact hl.symm

theorem localizedPhysicalOrderingError_eq_coherent_sub_quantum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) (y : Spatial.EuclideanSpace3) :
    localizedPhysicalOrderingError b L α N F hF hbound G y = localizedCoherentKernelIntegral b L α F G y -
      retainedExtractionElectronPairing b α N (physicalFrameKernelOperator b y F hF hbound)
        (inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y) := rfl

end Spatial.Analysis

end
end

section

/-! Exact original complementary number energy under the physical frame,
with number-root domains and graph inputs derived rather than assumed. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Bosons
variable {J : Type*}

theorem secondQuantizationNumberGraph_rootInput
    (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : PhononNumberFormGraph) :
    secondQuantizationNumberInput b U (numberHalfWeightedInput u) =
      numberHalfWeightedInput (secondQuantizationNumberGraph b U u) := by
  apply Subtype.ext
  change secondQuantization b U (numberDomainEmbedding (1/2) (by norm_num) u) =
    numberDomainEmbedding (1/2) (by norm_num) (secondQuantizationNumberGraph b U u)
  exact (secondQuantizationNumberGraph_embedding b U u).symm

/-- Original unscaled number-root covariance on the original complete graph. -/
theorem secondQuantizationNumberGraph_numberHalfMap
    (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : PhononNumberFormGraph) :
    numberHalfMap (secondQuantizationNumberGraph b U u) = secondQuantization b U (numberHalfMap u) := by
  change numberPower Sector (1/2) (numberHalfWeightedInput (secondQuantizationNumberGraph b U u)) =
    secondQuantization b U (numberPower Sector (1/2) (numberHalfWeightedInput u))
  rw [←secondQuantizationNumberGraph_rootInput,secondQuantization_numberHalf]

/-- Selected modal annihilation on the same original graph and mode image. -/
theorem secondQuantizationNumberGraph_annihilationHalfMap
    (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (j : J)
    (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap (U (b j)) (secondQuantizationNumberGraph b U u) =
      secondQuantization b U (ordinaryAnnihilationHalfMap (b j) u) := by
  rw [ordinaryAnnihilationHalfMap_apply,ordinaryAnnihilationHalfMap_apply,
    ←secondQuantizationNumberGraph_rootInput]
  exact (secondQuantization_annihilation_mode b U j (numberHalfWeightedInput u)).symm

/-- The exact complementary number form transforms with the retained basis,
with no loss, changed number operator or new domain packet. -/
theorem finiteModeComplementNumberEnergy_unitary {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (u : PhononNumberFormGraph) :
    finiteModeComplementNumberEnergy (unitaryImageBasis b U) (secondQuantizationNumberGraph b U u) =
      finiteModeComplementNumberEnergy b u := by
  unfold finiteModeComplementNumberEnergy
  simp only [secondQuantizationNumberGraph_numberHalfMap,unitaryImageBasis_apply,
    secondQuantizationNumberGraph_annihilationHalfMap,LinearIsometryEquiv.norm_map]

end Spatial.Bosons

end
end

section

/-! Exact induced-unitary transport on original electron-valued number graphs,
for the physical compression estimate with the original complementary energy. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

def secondQuantizationElectronNumberGraph (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (secondQuantizationNumberGraph b U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V

/-- The graph unitary embeds into the same original physical Fock unitary. -/
theorem secondQuantizationElectronNumberGraph_embedding (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (secondQuantizationElectronNumberGraph b U V) =
    (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V) := by
  let E := numberDomainEmbedding (1/2) (by norm_num)
  let T := (secondQuantizationNumberGraph b U).toContinuousLinearEquiv.toContinuousLinearMap
  let S := (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap
  change E.compLpL 2 volume (T.compLpL 2 volume V) = S.compLpL 2 volume (E.compLpL 2 volume V)
  apply Lp.ext
  filter_upwards [E.coeFn_compLpL (T.compLpL 2 volume V),T.coeFn_compLpL V,
    S.coeFn_compLpL (E.compLpL 2 volume V),E.coeFn_compLpL V] with x he ht hs hv
  rw [he,ht,hs,hv]
  exact secondQuantizationNumberGraph_embedding b U (V x)

/-- Exact energy integral transport; integrability comes from the original
number graph, without an additional energy hypothesis. -/
theorem finiteModeComplementNumberEnergy_electron_unitary {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun x : Spatial.EuclideanSpace3 => finiteModeComplementNumberEnergy (unitaryImageBasis b U)
      (secondQuantizationElectronNumberGraph b U V x)) ∧
    (∫ x : Spatial.EuclideanSpace3, finiteModeComplementNumberEnergy (unitaryImageBasis b U)
      (secondQuantizationElectronNumberGraph b U V x)) =
      ∫ x : Spatial.EuclideanSpace3, finiteModeComplementNumberEnergy b (V x) := by
  have he : (fun x : Spatial.EuclideanSpace3 => finiteModeComplementNumberEnergy (unitaryImageBasis b U)
      (secondQuantizationElectronNumberGraph b U V x)) =ᵐ[volume]
      (fun x => finiteModeComplementNumberEnergy b (V x)) := by
    filter_upwards [(secondQuantizationNumberGraph b U).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V] with x hx
    change secondQuantizationElectronNumberGraph b U V x = secondQuantizationNumberGraph b U (V x) at hx
    rw [hx,finiteModeComplementNumberEnergy_unitary]
  exact ⟨(electronComplementNumberEnergy_integral b V).1.congr he.symm,integral_congr_ae he⟩

/-- Original hard number support is inherited by the physical unitary lift. -/
theorem secondQuantization_electron_cutoff
    (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (N : ℕ)
    (Y : ElectronPhononSpace) (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    (cutoff Sector N).compLpL 2 volume
      ((secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y) =
      (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y := by
  let T := (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap
  have hc := (cutoff Sector N).coeFn_compLpL Y
  rw [hY] at hc
  apply Lp.ext
  filter_upwards [(cutoff Sector N).coeFn_compLpL (T.compLpL 2 volume Y),T.coeFn_compLpL Y,hc] with x ho ht hx
  rw [ho,ht]
  change cutoff Sector N (secondQuantization b U (Y x)) = secondQuantization b U (Y x)
  rw [←secondQuantization_cutoff,←hx]

/-- Exact original quadratic complementary form, in its existing norm form. -/
theorem secondQuantizationElectronNumberGraph_complement_form {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖numberHalfMap.compLpL 2 volume (secondQuantizationElectronNumberGraph b U V)‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (unitaryImageBasis b U (Sum.inl j))).compLpL 2 volume
        (secondQuantizationElectronNumberGraph b U V)‖^2 =
    ‖numberHalfMap.compLpL 2 volume V‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume V‖^2 := by
  rw [←(electronComplementNumberEnergy_integral (unitaryImageBasis b U)
    (secondQuantizationElectronNumberGraph b U V)).2,
    (finiteModeComplementNumberEnergy_electron_unitary b U V).2,
    (electronComplementNumberEnergy_integral b V).2]

/-- Norm conservation on original electron L², not only on each Fock fiber. -/
theorem secondQuantization_electron_norm (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (Y : ElectronPhononSpace) :
    ‖(secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y‖ = ‖Y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [(secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL Y] with x hx
  rw [hx]
  exact congrArg (fun r : ℝ => r^2) ((secondQuantization b U).norm_map (Y x))

end Spatial.Analysis

end
end
