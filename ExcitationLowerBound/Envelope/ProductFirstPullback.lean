import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationDerivatives
import ExcitationLowerBound.Envelope.CoordinateMultiplierModulus
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Analysis.Sobolev.Dilation
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Identities
import StrongCoupling.Analysis.Sobolev.Mollification
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.HermitianCutoffForms
import StrongCoupling.Spatial.Fourier.DistinguishedCoordinate
import StrongCoupling.Spatial.Fourier.MomentumNumberCore
import StrongCoupling.Spatial.Interaction.GrossTransform.UniformFormBound

/-!
# Product First Pullback
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Exact original electron Fourier momentum of the source envelope. -/
theorem broadEnvelopeVector_fourier_momentum (b : HilbertBasis J ℂ OneBoson)
    (ξ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) (u : (phononMomentum b j).domain) :
    (fun p : Spatial.EuclideanSpace3 => (-p j:ℂ) • physicalFourierUnitary
      (broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u.val) p) =ᵐ[volume]
      physicalFourierUnitary
        (broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (phononMomentum b j u)+
          Complex.I • broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) u.val) := by
  apply electronTranslationSlope_fourier_product (H := BosonicFockSpace) j
  have h := (broadEnvelopeVector_translation_hasDerivAt b ξ j u).tendsto_slope_zero
  have he (t : ℝ) (v : ElectronPhononSpace) : t⁻¹ • v=(t:ℂ)⁻¹ • v := by
    rw [← Complex.ofReal_inv]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hv : broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) u.val+
      (-Complex.I) • broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (phononMomentum b j u)=
      (-Complex.I) • (broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (phononMomentum b j u)+
        Complex.I • broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) u.val) := by
    simp only [smul_add,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,add_comm]
  rw [hv] at h
  simpa only [zero_add,zero_smul,neg_zero,bochner_translation_zero,he,momentumAxis] using h

/-- The literal source envelope lies in the original electron kinetic
modulus domain. The three original Fourier coordinates give its exact norm;
no kinetic domain or product-rule output is assumed. -/
theorem broadEnvelopeVector_momentum_modulus (b : HilbertBasis J ℂ OneBoson)
    (ξ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (u : BosonicFockSpace)
    (hP : ∀ j, u ∈ (phononMomentum b j).domain) :
    ∃ hJu : broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u ∈ freeMomentumModulus.domain,
      ‖freeMomentumModulus ⟨broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u,hJu⟩‖^2=
        ∑ j : Fin 3, ‖broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
          (phononMomentum b j ⟨u,hP j⟩)+
          Complex.I • broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) u‖^2 := by
  let U := broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u
  let W (j : Fin 3) := broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (phononMomentum b j ⟨u,hP j⟩)+Complex.I • broadEnvelopeVector b (ξ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) u
  let w (j : Fin 3) := physicalFourierUnitary (W j)
  obtain ⟨hFU,hnorm⟩ := coordinateMultiplier_modulus_graph (H := BosonicFockSpace)
    (physicalFourierUnitary U) w (fun j => broadEnvelopeVector_fourier_momentum b ξ j ⟨u,hP j⟩)
  let M := realMultiplier (H := BosonicFockSpace) (fun p : Spatial.EuclideanSpace3 => ‖p‖) volume
    ⟨physicalFourierUnitary U,hFU⟩
  let v : ElectronPhononSpace := physicalFourierUnitary.symm M
  have hg : (U,v) ∈ freeMomentumModulus.graph := by
    apply physicalSectorMultiplier_graph_of_fullFourier (fun p => ‖p‖) U v
    change (physicalFourierUnitary U,physicalFourierUnitary (physicalFourierUnitary.symm M)) ∈ _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (realMultiplier (H := BosonicFockSpace) (fun p : Spatial.EuclideanSpace3 => ‖p‖) volume).mem_graph
      ⟨physicalFourierUnitary U,hFU⟩
  have hJu := freeMomentumModulus.mem_domain_of_mem_graph hg
  refine ⟨hJu,?_⟩
  have hv : freeMomentumModulus ⟨U,hJu⟩=v :=
    freeMomentumModulus.mem_graph_snd_inj (freeMomentumModulus.mem_graph _) hg rfl
  rw [hv]
  change ‖physicalFourierUnitary.symm M‖^2=∑ j : Fin 3, ‖W j‖^2
  rw [LinearIsometryEquiv.norm_map]
  exact hnorm.trans (Finset.sum_congr rfl (fun j _ =>
    congrArg (fun x : ℝ => x^2) (physicalFourierUnitary.norm_map (W j))))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Source real compact smooth normalized profile at spatial scale R.
The actual project localization test is reused, including its normalization. -/
def broadEnvelopeTest (R : ℝ) (hR : 0 < R) : StrongCoupling.Analysis.Sobolev.Test :=
  electronLocalizationTest.dilate R hR

theorem broadEnvelopeTest_norm (R : ℝ) (hR : 0 < R) :
    ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)‖=1 := by
  rw [broadEnvelopeTest,StrongCoupling.Analysis.Sobolev.Test.toLp_dilate,LinearIsometryEquiv.norm_map,
    electronLocalizationTest_L2_norm]

lemma electronLocalizationTest_coordinateDerivative (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest).val x=
      (electronLocalizationProfileDerivative j x : ℂ) := by
  rw [StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative_apply]
  have he : (electronLocalizationTest.val : Spatial.EuclideanSpace3 → ℂ)=
      fun x => (electronLocalizationProfile x : ℂ) := funext electronLocalizationTest_apply
  rw [he]
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x
    ((electronLocalizationProfile_contDiff.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (Complex.ofRealCLM ∘ electronLocalizationProfile) x (momentumAxis j)=
    (electronLocalizationProfileDerivative j x : ℂ)
  rw [hc.fderiv]
  rfl

/-- Exact compact integration-by-parts cancellation for the actual REAL
source profile, in the original complex scalar L² inner product. -/
theorem electronLocalizationTest_inner_derivative_zero (j : Fin 3) :
    ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 electronLocalizationTest,
      StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)⟫_ℂ=0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, ((electronLocalizationProfile x*electronLocalizationProfileDerivative j x : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 electronLocalizationTest,
        StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)]
        with x hξ hd
      rw [hξ,hd,electronLocalizationTest_apply,electronLocalizationTest_coordinateDerivative]
      simp only [RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul]
      exact mul_comm _ _
    _ = 0 := by rw [integral_complex_ofReal,electronLocalizationProfile_derivative_cancellation,Complex.ofReal_zero]

theorem broadEnvelopeTest_inner_derivative_zero (R : ℝ) (hR : 0 < R) (j : Fin 3) :
    ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR),
      StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j (broadEnvelopeTest R hR))⟫_ℂ=0 := by
  rw [broadEnvelopeTest,StrongCoupling.Analysis.Sobolev.Test.toLp_dilate,
    StrongCoupling.Analysis.Sobolev.Test.toLp_coordinateDerivative_dilate,inner_smul_right_eq_smul,
    LinearIsometryEquiv.inner_map_map,electronLocalizationTest_inner_derivative_zero,smul_zero]

/-- Exact source R⁻² kinetic error, before taking the broad-envelope limit. -/
theorem broadEnvelopeTest_derivative_norm_sq (R : ℝ) (hR : 0 < R) (j : Fin 3) :
    ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j (broadEnvelopeTest R hR))‖^2=
      R⁻¹^2*‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
        (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖^2 := by
  rw [broadEnvelopeTest,StrongCoupling.Analysis.Sobolev.Test.toLp_coordinateDerivative_dilate,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le),LinearIsometryEquiv.norm_map,mul_pow]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Exact scalar/Fock factorization on the same physical envelope. This
identifies the kinetic cross term without a pointwise representative choice. -/
theorem broadEnvelopeVector_inner (b : HilbertBasis J ℂ OneBoson)
    (ξ η : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (u v : BosonicFockSpace) :
    ⟪broadEnvelopeVector b ξ u,broadEnvelopeVector b η v⟫_ℂ=⟪ξ,η⟫_ℂ*⟪u,v⟫_ℂ := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, ⟪ξ x,η x⟫_ℂ*⟪u,v⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [broadEnvelopeVector_ae b ξ u,broadEnvelopeVector_ae b η v] with x hu hv
      rw [hu,hv]
      dsimp only [broadEnvelopeRepresentative]
      rw [inner_smul_left,inner_smul_right,LinearIsometryEquiv.inner_map_map]
      simp only [RCLike.inner_apply]
      ring
    _ = _ := by rw [integral_mul_const,L2.inner_def]

/-- Vanishing source scalar cross term gives the exact kinetic norm square;
this estimate is sign independent and retains the original Fock vectors. -/
theorem broadEnvelopeVector_kinetic_norm_sq (b : HilbertBasis J ℂ OneBoson)
    (ξ η : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3))
    (hξη : ⟪ξ,η⟫_ℂ=0) (u v : BosonicFockSpace) :
    ‖broadEnvelopeVector b ξ v+Complex.I • broadEnvelopeVector b η u‖^2=
      ‖ξ‖^2*‖v‖^2+‖η‖^2*‖u‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),inner_smul_right,broadEnvelopeVector_inner,hξη,zero_mul,
    mul_zero,RCLike.zero_re,mul_zero,add_zero,norm_smul,Complex.norm_I,one_mul,
    broadEnvelopeVector_norm,broadEnvelopeVector_norm,mul_pow,mul_pow]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The same literal envelope preserves every original number-power graph.
The statement includes its actual output, not an assumed domain witness. -/
theorem broadEnvelopeVector_numberPower_graph (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (r : ℝ)
    (u v : BosonicFockSpace) (huv : (u,v) ∈ (numberPower Sector r).graph) :
    (broadEnvelopeVector b ξ u,broadEnvelopeVector b ξ v) ∈
      (physicalNumberPower r).graph := by
  have h := (scalarDiagonal_graph_iff Sector (numberPowerCoefficient r) (u,v)).mp huv
  apply (bochnerDiagonal_graph_iff_ae volume Sector (numberPowerCoefficient r) _ _).mpr
  filter_upwards [broadEnvelopeVector_ae b ξ u,broadEnvelopeVector_ae b ξ v] with x hu hv
  rw [hu,hv]
  apply (scalarDiagonal_graph_iff Sector (numberPowerCoefficient r) _).mpr
  intro n
  change ξ x • fockTranslation b x v n =
    (numberPowerCoefficient r n : ℂ) • (ξ x • fockTranslation b x u n)
  rw [fockTranslation_sector,fockTranslation_sector,h n,map_smul]
  simp only [smul_smul,mul_comm]

/-- Actual original physical number-domain input, constructed from the
original fiber graph with no added domain hypothesis. -/
def broadEnvelopeNumberInput (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (r : ℝ)
    (u : (numberPower Sector r).domain) : (physicalNumberPower r).domain :=
  ⟨broadEnvelopeVector b ξ u.val,(physicalNumberPower r).mem_domain_of_mem_graph
    (broadEnvelopeVector_numberPower_graph b ξ r _ _ ((numberPower Sector r).mem_graph u))⟩

theorem broadEnvelopeNumberInput_action (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (r : ℝ)
    (u : (numberPower Sector r).domain) :
    physicalNumberPower r (broadEnvelopeNumberInput b ξ r u)=
      broadEnvelopeVector b ξ (numberPower Sector r u) :=
  (physicalNumberPower r).mem_graph_snd_inj ((physicalNumberPower r).mem_graph _)
    (broadEnvelopeVector_numberPower_graph b ξ r _ _ ((numberPower Sector r).mem_graph u)) rfl

/-- Exact unscaled physical number-energy identity for the source envelope. -/
theorem broadEnvelopeNumberInput_norm (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (r : ℝ)
    (u : (numberPower Sector r).domain) :
    ‖physicalNumberPower r (broadEnvelopeNumberInput b ξ r u)‖=
      ‖ξ‖*‖numberPower Sector r u‖ := by
  rw [broadEnvelopeNumberInput_action,broadEnvelopeVector_norm]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
variable {J : Type*}

/-- Exact source kinetic identity for the actual real compact broad profile,
on the original momentum domain, with its explicit R⁻² error. -/
theorem broadEnvelopeTest_momentum_modulus (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : BosonicFockSpace)
    (hP : ∀ j, u ∈ (phononMomentum b j).domain) :
    ∃ hK : broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u ∈
        freeMomentumModulus.domain,
      ‖freeMomentumModulus ⟨broadEnvelopeVector b
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u,hK⟩‖^2=
      (∑ j : Fin 3, ‖phononMomentum b j ⟨u,hP j⟩‖^2)+
        R⁻¹^2*(∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
          (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖^2)*‖u‖^2 := by
  obtain ⟨hK,hn⟩ := broadEnvelopeVector_momentum_modulus b
    (StrongCoupling.Analysis.Sobolev.ofTest 1 (broadEnvelopeTest R hR)) u hP
  simp only [StrongCoupling.Analysis.Sobolev.ofTest_zeroth,StrongCoupling.Analysis.Sobolev.ofTest_first_coordinate] at hK hn
  refine ⟨hK,hn.trans ?_⟩
  calc
    _ = ∑ j : Fin 3, (‖phononMomentum b j ⟨u,hP j⟩‖^2+
        R⁻¹^2*‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
          (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖^2*‖u‖^2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [broadEnvelopeVector_kinetic_norm_sq b _ _ (broadEnvelopeTest_inner_derivative_zero R hR j),
        broadEnvelopeTest_norm,one_pow,one_mul,broadEnvelopeTest_derivative_norm_sq]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]

/-- The source envelope transports the exact original common fiber form
domain into the exact original full form domain. -/
theorem broadEnvelopeVector_fullForm_mem (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) :
    broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u.val ∈
      freeFormOperator.domain := by
  have hdom := (jointMomentumNumber_domain b u.val).mp u.property
  have hP : ∀ j, u.val ∈ (phononMomentum b j).domain :=
    fun j => (Submodule.mem_iInf _).mp hdom.1 j
  rw [freeForm_domain_intersection]
  exact ⟨(broadEnvelopeTest_momentum_modulus b R hR u.val hP).choose,
    (physicalNumberPower (1/2)).mem_domain_of_mem_graph
      (broadEnvelopeVector_numberPower_graph b
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) (1/2) _ _
        ((numberPower Sector (1/2)).mem_graph ⟨u.val,hdom.2⟩))⟩

def broadEnvelopeFormInput (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) : FreeFormDomain :=
  ⟨broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u.val,
    broadEnvelopeVector_fullForm_mem b R hR u⟩

theorem broadEnvelopeFormInput_norm (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) :
    ‖(broadEnvelopeFormInput b R hR u).val‖=‖u.val‖ := by
  change ‖broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u.val‖=‖u.val‖
  rw [broadEnvelopeVector_norm,broadEnvelopeTest_norm,one_mul]

/-- Kinetic energy of the actual original full-domain envelope. -/
theorem broadEnvelopeFormInput_kinetic (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) :
    ‖freeMomentumModulus (freeFormMomentumModulusInput (broadEnvelopeFormInput b R hR u))‖^2=
      (∑ j : Fin 3, ‖jointMomentumNumber b u (.inl j)‖^2)+
        R⁻¹^2*(∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
          (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖^2)*‖u.val‖^2 := by
  have hdom := (jointMomentumNumber_domain b u.val).mp u.property
  have hP : ∀ j, u.val ∈ (phononMomentum b j).domain :=
    fun j => (Submodule.mem_iInf _).mp hdom.1 j
  obtain ⟨hK,hn⟩ := broadEnvelopeTest_momentum_modulus b R hR u.val hP
  have he : freeFormMomentumModulusInput (broadEnvelopeFormInput b R hR u)=
      ⟨broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u.val,hK⟩ :=
    Subtype.ext rfl
  rw [he,hn]
  congr 1

/-- Exact original unscaled number energy of that same full-domain vector. -/
theorem broadEnvelopeFormInput_number (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) :
    ‖physicalNumberPower (1/2) (uniformRootInput (broadEnvelopeFormInput b R hR u))‖=
      ‖jointMomentumNumber b u (.inr ())‖ := by
  have hdom := (jointMomentumNumber_domain b u.val).mp u.property
  have hg := broadEnvelopeVector_numberPower_graph b
    (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) (1/2) _ _
    ((numberPower Sector (1/2)).mem_graph ⟨u.val,hdom.2⟩)
  have he := (physicalNumberPower (1/2)).mem_graph_snd_inj
    ((physicalNumberPower (1/2)).mem_graph (uniformRootInput (broadEnvelopeFormInput b R hR u))) hg
    (show (uniformRootInput (broadEnvelopeFormInput b R hR u)).val=
      broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u.val by
      rw [uniformRootInput_val,freeFormDomainInclusion_apply]
      rfl)
  rw [he,broadEnvelopeVector_norm,broadEnvelopeTest_norm,one_mul,jointMomentumNumber_apply]
  rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SecondCountableTopology E]

theorem productUnitary_first_pullback (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (ρ : X → X) (hρ : MeasurePreserving ρ μ μ)
    (u : Lp (Lp E 2 ν) 2 μ) :
    productUnitary μ ν (Lp.compMeasurePreserving ρ hρ u) =
      Lp.compMeasurePreserving (Prod.map ρ id) (hρ.prod (MeasurePreserving.id ν))
        (productUnitary μ ν u) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let w := Lp.compMeasurePreserving ρ hρ u
  let v := productUnitary μ ν u
  have hm : MeasurableSet {p : X × Y | productUnitary μ ν w p = v (ρ p.1,p.2)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable v).measurable.comp
        ((hρ.measurable.comp measurable_fst).prodMk measurable_snd))
  have hmid : ∀ᵐ p ∂μ.prod ν, productUnitary μ ν w p = v (ρ p.1,p.2) := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [productUnitary_sections μ ν w,Lp.coeFn_compMeasurePreserving u hρ,
      hρ.quasiMeasurePreserving.ae (productUnitary_sections μ ν u)] with x hw hx hu
    filter_upwards [hw,hu] with y hwy huy
    exact hwy.trans ((congrArg (fun f : Lp E 2 ν => f y) hx).trans huy.symm)
  apply Lp.ext
  filter_upwards [hmid,Lp.coeFn_compMeasurePreserving v (hρ.prod (MeasurePreserving.id ν))] with p hp hq
  exact hp.trans hq.symm

omit [SecondCountableTopology E] in
theorem amplify_pullback (μ : Measure X) (ρ : X → X) (hρ : MeasurePreserving ρ μ μ)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (u : Lp E 2 μ) :
    amplify μ T (Lp.compMeasurePreserving ρ hρ u) =
      Lp.compMeasurePreserving ρ hρ (amplify μ T u) := by
  apply Lp.ext
  filter_upwards [amplify_ae μ T (Lp.compMeasurePreserving ρ hρ u),
    Lp.coeFn_compMeasurePreserving u hρ,
    Lp.coeFn_compMeasurePreserving (amplify μ T u) hρ,
    hρ.quasiMeasurePreserving.ae (amplify_ae μ T u)] with x hL hU hR hT
  exact hL.trans ((congrArg T hU).trans (hT.symm.trans hR.symm))

end Spatial.Bosons

end
end
