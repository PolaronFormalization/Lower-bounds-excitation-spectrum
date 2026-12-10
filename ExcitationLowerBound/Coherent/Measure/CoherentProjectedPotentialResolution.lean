import ExcitationLowerBound.Coherent.Measure.CoherentElectronAnnihilationMoments
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedField
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.MomentumCommutators
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality

/-!
# Coherent Projected Potential Resolution
-/

section

/-! Literal projected packet annihilation in the original moving frame.
Finite kernel linearity and covariance are reused from verified foundations. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Bosons

private theorem ordinaryAnnihilationHalfMap_eq_fiber (f : OneBoson) (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap f u = fiberOrdinaryAnnihilator f u := by
  rw [ordinaryAnnihilationHalfMap_apply]
  unfold fiberOrdinaryAnnihilator
  apply congrArg (ordinaryAnnihilation f)
  apply Subtype.ext
  exact numberDomainEmbedding_apply (1/2) (by norm_num) u

theorem ordinaryAnnihilationHalfMap_sum_modes {d : ℕ} (v : Fin d → OneBoson)
    (c : Fin d → ℂ) (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap (∑ j : Fin d, c j • v j) u =
      ∑ j : Fin d, starRingEnd ℂ (c j) • ordinaryAnnihilationHalfMap (v j) u := by
  classical
  have hz : fiberOrdinaryAnnihilator 0 u = 0 := by
    simpa only [zero_smul,map_zero] using commutatorAnnihilator_smul_coefficient 0 (0:OneBoson) u
  have hs (F : Finset (Fin d)) : fiberOrdinaryAnnihilator (∑ j ∈ F, c j • v j) u =
      ∑ j ∈ F, starRingEnd ℂ (c j) • fiberOrdinaryAnnihilator (v j) u := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hz
    | @insert j F hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,fiberOrdinaryAnnihilator_add_kernel,
        commutatorAnnihilator_smul_coefficient,ih]
  simp_rw [ordinaryAnnihilationHalfMap_eq_fiber]
  exact hs Finset.univ

theorem secondQuantization_annihilationHalfMap {K : Type*} (b : HilbertBasis K ℂ OneBoson)
    (T : OneBoson ≃ₗᵢ[ℂ] OneBoson) (f : OneBoson) (u : PhononNumberFormGraph) :
    secondQuantization b T (ordinaryAnnihilationHalfMap f u) =
      ordinaryAnnihilationHalfMap (T f) (secondQuantizationNumberGraph b T u) := by
  simpa only [ordinaryAnnihilationHalfMap_apply] using secondQuantization_annihilation b T f u

end Spatial.Bosons
namespace Spatial.Analysis
open Spatial.Bosons

/-- The literal projected packet is resolved in the same moved modes as the
coherent law, using the packet itself to retain precisely its coefficients. -/
theorem momentumCubeFourierProjectedPacket_coherent_sum {J : Type*}
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (y x : Spatial.EuclideanSpace3) :
    momentumCubeFourierProjectedPacket Λ h hΛ y x =
      ∑ j : Fin (momentumCubeModeCount Λ h hΛ),
        ⟪oneBosonModulation y (b (Sum.inl j)),momentumCubeFourierProjectedPacket Λ h hΛ y x⟫_ℂ •
          oneBosonModulation y (b (Sum.inl j)) := by
  have hp : momentumCubeProjection Λ h hΛ y (momentumCubeFourierProjectedPacket Λ h hΛ y x) =
      momentumCubeFourierProjectedPacket Λ h hΛ y x := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact momentumCubeProjection_mem Λ h hΛ y _
  exact hp.symm.trans (momentumCubeProjection_eq_coherent_sum Λ h hΛ b hb y _)

/-- Pointwise projected annihilation on the original complete graph, transported
through the original Γ frame with the exact conjugate mode coefficients. -/
theorem momentumCubeProjectedAnnihilation_frame_sum {J : Type*}
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (y x : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap (momentumCubeFourierProjectedPacket Λ h hΛ y x)
      (secondQuantizationNumberGraph b (oneBosonModulation y) u) =
    secondQuantization b (oneBosonModulation y)
      (∑ j : Fin (momentumCubeModeCount Λ h hΛ),
        coherentCubeModeCoefficient b Λ h hΛ y j x • ordinaryAnnihilationHalfMap (b (Sum.inl j)) u) := by
  rw [momentumCubeFourierProjectedPacket_coherent_sum Λ h hΛ b hb y x,
    ordinaryAnnihilationHalfMap_sum_modes]
  simp_rw [← secondQuantization_annihilationHalfMap]
  simp only [map_sum,map_smul,coherentCubeModeCoefficient]

theorem momentumCubeProjectedAnnihilation_frame_pairing {J : Type*}
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (y x : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph) :
    ⟪numberDomainEmbedding (1/2) (by norm_num) (secondQuantizationNumberGraph b (oneBosonModulation y) u),
      ordinaryAnnihilationHalfMap (momentumCubeFourierProjectedPacket Λ h hΛ y x)
        (secondQuantizationNumberGraph b (oneBosonModulation y) u)⟫_ℂ =
      ∑ j : Fin (momentumCubeModeCount Λ h hΛ), coherentCubeModeCoefficient b Λ h hΛ y j x *
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,ordinaryAnnihilationHalfMap (b (Sum.inl j)) u⟫_ℂ := by
  rw [secondQuantizationNumberGraph_embedding,momentumCubeProjectedAnnihilation_frame_sum Λ h hΛ b hb y x u,
    LinearIsometryEquiv.inner_map_map,inner_sum]
  simp only [inner_smul_right]

def coherentInverseFiberNumberGraph {K : Type*} (b : HilbertBasis K ℂ OneBoson)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 volume (fiberRootRepresentative R)

/-- The inverse-frame graph is the existing physical root representative,
with no assumed number-domain lift or substitution of representatives. -/
theorem coherentInverseFiberNumberGraph_frame_ae {K : Type*} (b : HilbertBasis K ℂ OneBoson)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    (fun x => secondQuantizationNumberGraph b (oneBosonModulation y) (coherentInverseFiberNumberGraph b y R x)) =ᵐ[volume]
      fiberRootRepresentative R := by
  filter_upwards [(secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (fiberRootRepresentative R)] with x hx
  change coherentInverseFiberNumberGraph b y R x =
    (secondQuantizationNumberGraph b (oneBosonModulation y)).symm (fiberRootRepresentative R x) at hx
  rw [hx,LinearIsometryEquiv.apply_symm_apply]

/-- The two existing graph inclusions agree on their common physical carrier. -/
private theorem numberGraph_embedding_eq_inclusion (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) u = numberDomainInclusion Sector (1/2) (by norm_num) u := by
  rw [numberDomainEmbedding_apply,numberDomainInclusion_apply]
  rfl

def coherentCubeFullModeMultiplier {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (j : Fin d) : ElectronPhononSpace →L[ℂ] ElectronPhononSpace :=
  boundedMultiplier (coherentCubeModeCoefficient b Λ h hΛ y j)
    (continuous_coherentCubeModeCoefficient b Λ h hΛ y j).measurable
    (Eventually.of_forall (coherentCubeModeCoefficient_norm_le b Λ h hΛ y j))

/-- The original fiberwise projected annihilator expectation is exactly the
finite sum of bounded-mode annihilator expectations in the inverse frame. -/
theorem projectedAnnihilatorClass_coherent_pairing {J : Type*}
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    ⟪(show ElectronPhononSpace from fiberPhysicalRootInput R),
      fiberAnnihilatorClass (momentumCubeFourierProjectedPacket Λ h hΛ y)
        (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
        (Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)) R⟫_ℂ =
    ∑ j : Fin (momentumCubeModeCount Λ h hΛ),
      ⟪(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (coherentInverseFiberNumberGraph b y R),
        coherentCubeFullModeMultiplier b Λ h hΛ y j
          ((ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume (coherentInverseFiberNumberGraph b y R))⟫_ℂ := by
  let U := coherentInverseFiberNumberGraph b y R
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let F := momentumCubeFourierProjectedPacket Λ h hΛ y
  let g (j : Fin (momentumCubeModeCount Λ h hΛ)) (x : Spatial.EuclideanSpace3) : ℂ :=
    coherentCubeModeCoefficient b Λ h hΛ y j x *
      ⟪numberDomainEmbedding (1/2) (by norm_num) (U x),ordinaryAnnihilationHalfMap (b (Sum.inl j)) (U x)⟫_ℂ
  have hj (j : Fin (momentumCubeModeCount Λ h hΛ)) : Integrable (g j) ∧
      (∫ x : Spatial.EuclideanSpace3, g j x) =
        ⟪Y,coherentCubeFullModeMultiplier b Λ h hΛ y j
          ((ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U)⟫_ℂ := by
    let Z := (ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U
    have he : (fun x => ⟪Y x,(coherentCubeFullModeMultiplier b Λ h hΛ y j Z) x⟫_ℂ) =ᵐ[volume] g j := by
      filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
        boundedMultiplier_ae (coherentCubeModeCoefficient b Λ h hΛ y j)
          (continuous_coherentCubeModeCoefficient b Λ h hΛ y j).measurable
          (Eventually.of_forall (coherentCubeModeCoefficient_norm_le b Λ h hΛ y j)) Z,
        (ordinaryAnnihilationHalfMap (b (Sum.inl j))).coeFn_compLpL U] with x hy hm ha
      change coherentCubeModeCoefficient b Λ h hΛ y j x • Z x =
        coherentCubeFullModeMultiplier b Λ h hΛ y j Z x at hm
      change Y x = numberDomainEmbedding (1/2) (by norm_num) (U x) at hy
      rw [hy,← hm,ha,inner_smul_right]
    refine ⟨(L2.integrable_inner (𝕜 := ℂ) Y (coherentCubeFullModeMultiplier b Λ h hΛ y j Z)).congr he,?_⟩
    rw [L2.inner_def]
    exact (integral_congr_ae he).symm
  have he : (fun x => ⟪(show ElectronPhononSpace from fiberPhysicalRootInput R) x,
      fiberAnnihilatorClass F (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
        (Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)) R x⟫_ℂ) =ᵐ[volume]
      (fun x => ∑ j : Fin (momentumCubeModeCount Λ h hΛ), g j x) := by
    filter_upwards [fiberRootRepresentative_ambient R,
      fiberAnnihilatorClass_ae F (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
        (Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)) R,
      coherentInverseFiberNumberGraph_frame_ae b y R] with x hbase hann hframe
    rw [← hbase,hann]
    change ⟪numberDomainInclusion Sector (1/2) (by norm_num) (fiberRootRepresentative R x),
      fiberOrdinaryAnnihilator (F x) (fiberRootRepresentative R x)⟫_ℂ = _
    rw [← numberGraph_embedding_eq_inclusion,← ordinaryAnnihilationHalfMap_eq_fiber,← hframe]
    exact momentumCubeProjectedAnnihilation_frame_pairing Λ h hΛ b hb y x (U x)
  rw [L2.inner_def,integral_congr_ae he,integral_finsetSum _ (fun j _ => (hj j).1)]
  exact Finset.sum_congr rfl (fun j _ => (hj j).2)

theorem coherentInverseFiberNumberGraph_embedding {K : Type*} (b : HilbertBasis K ℂ OneBoson)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (coherentInverseFiberNumberGraph b y R) =
      (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (show ElectronPhononSpace from fiberPhysicalRootInput R) := by
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL (coherentInverseFiberNumberGraph b y R),
    (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (show ElectronPhononSpace from fiberPhysicalRootInput R),
    coherentInverseFiberNumberGraph_frame_ae b y R,fiberRootRepresentative_ambient R] with x he hi hf ha
  change _ = (secondQuantization b (oneBosonModulation y)).symm
    ((show ElectronPhononSpace from fiberPhysicalRootInput R) x) at hi
  rw [he,hi]
  apply (secondQuantization b (oneBosonModulation y)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← secondQuantizationNumberGraph_embedding,hf,
    numberGraph_embedding_eq_inclusion,ha]

theorem coherentInverseFiberNumberGraph_cutoff {J : Type*} {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) (N : ℕ)
    (hR : (cutoff Sector N).compLpL 2 volume (show ElectronPhononSpace from fiberPhysicalRootInput R) =
      (show ElectronPhononSpace from fiberPhysicalRootInput R)) :
    (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (coherentInverseFiberNumberGraph b y R)) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (coherentInverseFiberNumberGraph b y R) := by
  rw [coherentInverseFiberNumberGraph_embedding]
  let V : ElectronPhononSpace := fiberPhysicalRootInput R
  let A := (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hr := (cutoff Sector N).coeFn_compLpL V
  rw [hR] at hr
  apply Lp.ext
  filter_upwards [(cutoff Sector N).coeFn_compLpL (A.compLpL 2 volume V),A.coeFn_compLpL V,hr] with x ho ha hv
  rw [ho,ha]
  change cutoff Sector N ((secondQuantization b (oneBosonModulation y)).symm (V x)) =
    (secondQuantization b (oneBosonModulation y)).symm (V x)
  rw [← secondQuantization_inverse_cutoff b (oneBosonModulation y) N,← hv]

/-- Exact finite-mode first moment for the literal original projected
annihilator class, on its existing physical root domain. -/
theorem projectedAnnihilatorClass_coherent_first_moment {J : Type*}
    (Λ h α : ℝ) (hΛ : 0 < Λ) (hα : 0 < α)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) (N : ℕ)
    (hR : (cutoff Sector N).compLpL 2 volume (show ElectronPhononSpace from fiberPhysicalRootInput R) =
      (show ElectronPhononSpace from fiberPhysicalRootInput R)) :
    let U := coherentInverseFiberNumberGraph b y R
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    Integrable (fun z : Fin (momentumCubeModeCount Λ h hΛ) → ℂ => ∑ j : Fin (momentumCubeModeCount Λ h hΛ),
      z j * ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y,
        coherentCubeModeMultiplier b Λ h hΛ y j ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y)⟫_ℂ) ∧
    (((α^2/Real.pi)^(momentumCubeModeCount Λ h hΛ):ℝ):ℂ) *
      (∫ z : Fin (momentumCubeModeCount Λ h hΛ) → ℂ, ∑ j : Fin (momentumCubeModeCount Λ h hΛ),
        z j * ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y,
          coherentCubeModeMultiplier b Λ h hΛ y j ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y)⟫_ℂ) =
      (α:ℂ)⁻¹ * ⟪(show ElectronPhononSpace from fiberPhysicalRootInput R),
        fiberAnnihilatorClass (momentumCubeFourierProjectedPacket Λ h hΛ y)
          (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
          (Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)) R⟫_ℂ := by
  let U := coherentInverseFiberNumberGraph b y R
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  have hcut := coherentInverseFiberNumberGraph_cutoff b y R N hR
  have hj (j : Fin (momentumCubeModeCount Λ h hΛ)) :=
    finiteModeCoherentEvaluation_electron_annihilation_first_moment b α hα N U hcut j
      (coherentCubeModeCoefficient b Λ h hΛ y j)
      (continuous_coherentCubeModeCoefficient b Λ h hΛ y j).measurable
      (Eventually.of_forall (coherentCubeModeCoefficient_norm_le b Λ h hΛ y j))
  refine ⟨integrable_finsetSum _ (fun j _ => (hj j).1),?_⟩
  dsimp only [coherentCubeModeMultiplier]
  rw [integral_finsetSum _ (fun j _ => (hj j).1),Finset.mul_sum]
  push_cast
  simp_rw [(hj _).2]
  rw [← Finset.mul_sum,projectedAnnihilatorClass_coherent_pairing Λ h hΛ b hb y R]
  rfl

/-- Original creation/annihilation adjointness supplies the factor two in
the physical projected-field interaction, with no reality assumption on modes. -/
theorem projectedFieldOutput_re_eq_twice_annihilator
    (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    (⟪(show ElectronPhononSpace from fiberPhysicalRootInput R),projectedFieldOutput Λ h hΛ y R⟫_ℂ).re =
      2*(⟪(show ElectronPhononSpace from fiberPhysicalRootInput R),
        fiberAnnihilatorClass (momentumCubeFourierProjectedPacket Λ h hΛ y)
          (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
          (Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)) R⟫_ℂ).re := by
  let F := momentumCubeFourierProjectedPacket Λ h hΛ y
  have hp := fiberPointwise_pairing F
    (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
    (Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)) R R
  have hc := inner_re_symm (𝕜 := ℂ) (show ElectronPhononSpace from fiberPhysicalRootInput R)
    (fiberCreatorClass F (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
      (Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)) R)
  have hr := congrArg Complex.re hp
  rw [projectedFieldOutput,inner_add_right,Complex.add_re]
  simp only [RCLike.re_eq_complex_re] at hc
  dsimp only [F] at hc hr
  linarith

end Spatial.Analysis

end
end

section

/-! Exact Gaussian resolution of the original projected interaction on a
localized physical root. The original weak electron graph supplies all density
fields; its zeroth component is identified before taking any integral. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
local notation "cv" => dilationAmplitude (2*Real.pi)
variable {J I : Type*} [Countable I]

private theorem real_integrated_interaction {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (S : Z → ℂ) (hi : Integrable S μ) (C a c : ℝ) (A B : ℂ)
    (hm : (C:ℂ)*(∫ z, S z ∂μ) = (a:ℂ)*A) (hf : B.re = 2*A.re) :
    C*(∫ z, -2*c*(S z).re ∂μ) = -a*c*B.re := by
  have hr := congrArg Complex.re hm
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hri : (∫ z, (S z).re ∂μ) = (∫ z, S z ∂μ).re := integral_re hi
  rw [← hri] at hr
  rw [integral_const_mul,hf]
  calc
    _ = (-2*c)*(C*(∫ z, (S z).re ∂μ)) := by ring
    _ = _ := by rw [hr]; ring

theorem coherentPotentialPairing_projected_resolution
    (Λ h L α : ℝ) (hΛ : 0 < Λ) (hα : 0 < α)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot)
    (hR : (show ElectronPhononSpace from fiberPhysicalRootInput R) =
      electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) :
    Integrable (fun z => coherentPotentialPairing b e L α N G (y,z)) ∧
    ((α^2/Real.pi)^(momentumCubeModeCount Λ h hΛ)) *
      (∫ z, coherentPotentialPairing b e L α N G (y,z)) =
      -α⁻¹ * (⟪(show ElectronPhononSpace from fiberPhysicalRootInput R),
        (cv:ℂ) • projectedFieldOutput Λ h hΛ y R⟫_ℂ).re := by
  let Y := inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y
  have hY : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (coherentInverseFiberNumberGraph b y R) = Y := by
    rw [coherentInverseFiberNumberGraph_embedding,hR]
    rfl
  have hcut : (cutoff Sector N).compLpL 2 volume
      (show ElectronPhononSpace from fiberPhysicalRootInput R) =
        (show ElectronPhononSpace from fiberPhysicalRootInput R) := by
    rw [hR]
    exact electronLocalization_numberSupport L y N _ hG
  have hm := projectedAnnihilatorClass_coherent_first_moment Λ h α hΛ hα b hb y R N hcut
  dsimp only at hm
  rw [hY] at hm
  let S := fun z : Fin (momentumCubeModeCount Λ h hΛ) → ℂ =>
    ∑ j : Fin (momentumCubeModeCount Λ h hΛ), z j *
      ⟪(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y,
        coherentCubeModeMultiplier b Λ h hΛ y j
          ((finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y)⟫_ℂ
  have hp (z : Fin (momentumCubeModeCount Λ h hΛ) → ℂ) :
      coherentPotentialPairing b e L α N G (y,z) = -2*cv*(S z).re := by
    rw [coherentPotentialPairing,coherentClassicalField_potential_eq_packet_modes Λ h hΛ b hb e]
    simp_rw [finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hG y]
    rfl
  have hi : Integrable S := hm.1
  refine ⟨(hi.re.const_mul (-2*cv)).congr (Eventually.of_forall (fun z => (hp z).symm)),?_⟩
  rw [show (fun z => coherentPotentialPairing b e L α N G (y,z)) =
    (fun z => -2*cv*(S z).re) from funext hp]
  have he := real_integrated_interaction volume S hi
    ((α^2/Real.pi)^(momentumCubeModeCount Λ h hΛ)) α⁻¹ cv _ _
    (by simpa only [Complex.ofReal_inv] using hm.2)
    (projectedFieldOutput_re_eq_twice_annihilator Λ h hΛ y R)
  have hs : (⟪(show ElectronPhononSpace from fiberPhysicalRootInput R),
      (cv:ℂ) • projectedFieldOutput Λ h hΛ y R⟫_ℂ).re =
      cv*(⟪(show ElectronPhononSpace from fiberPhysicalRootInput R),
        projectedFieldOutput Λ h hΛ y R⟫_ℂ).re := by
    rw [inner_smul_right]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hs]
  exact he.trans (mul_assoc _ _ _)

/-- The exact radial second moment of the same original localized section.
The selected number term is retained for cancellation against its complement. -/
theorem unshiftedLocalizedCoherentSection_exact_field_moment {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) :
    let u := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    let V := inverseFrameLocalizedElectronNumberGraph b L U y
    Integrable (fun z : Fin d → ℂ => ‖coherentClassicalField b (y,z)‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α u y z‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖coherentClassicalField b (y,z)‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α u y z‖^2) =
      (α^2)⁻¹ * ((∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume V‖^2) +
        (d:ℝ)*‖electronLocalization L y u‖^2) := by
  let u := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let V := inverseFrameLocalizedElectronNumberGraph b L U y
  have he := inverseFrameLocalizedElectronNumberGraph_embedding b L U y
  have hcut : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V := by
    rw [he]
    exact inverseFrameLocalizedElectronState_cutoff b L N u hU y
  have hm := finiteModeCoherentEvaluation_electron_second_moment b α hα N V hcut
  rw [he] at hm
  have hn : ‖inverseFrameLocalizedElectronState b L u y‖ = ‖electronLocalization L y u‖ :=
    electron_compLp_unitary_norm (secondQuantization b (oneBosonModulation y)).symm _
  change ‖inverseFrameLocalizedElectronState b L
    ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y‖ = _ at hn
  rw [hn] at hm
  simpa only [coherentClassicalField_norm_sq, unshiftedLocalizedCoherentSection] using hm

end Spatial.Analysis

end
end
