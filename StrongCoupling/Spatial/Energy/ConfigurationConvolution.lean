import StrongCoupling.Analysis.Sobolev.Convolution
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationCutoffs
import StrongCoupling.Spatial.Energy.FiniteConfigurationCutoffs

/-!
# Configuration Convolution
-/

section

/-! The spatial cutoff product rule on the original maximal total-momentum
operator. Only the simultaneous translation derivative is used. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}

/-- Translating the actual product translates its coefficient as well. -/
theorem finiteConfigurationCutoffMap_translation (b : HilbertBasis J ℂ OneBoson)
    (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ) (u : BosonicFockSpace) :
    fockTranslation b (t • Spatial.Analysis.momentumAxis j) (finiteConfigurationCutoffMap M R u) =
      shiftedFiniteConfigurationCutoffMap M R j t
        (fockTranslation b (t • Spatial.Analysis.momentumAxis j) u) := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  have ht := fockTranslation_kernel_ae b (t • Spatial.Analysis.momentumAxis j) u n
  have htM := fockTranslation_kernel_ae b (t • Spatial.Analysis.momentumAxis j)
    (finiteConfigurationCutoffMap M R u) n
  simp only [ordinarySectorKernel_physicalSector] at ht htM
  have hshift := (configurationShift_preserving n (t • Spatial.Analysis.momentumAxis j)).quasiMeasurePreserving.ae
    (fockSpatialMultiplier_ae (finiteCutoffCoefficient M R) (finiteCutoffCoefficient_measurable M R) zero_le_one
    (finiteCutoffCoefficient_bound M R) (finiteCutoffCoefficient_permutation M R) u n)
  have hM := fockSpatialMultiplier_ae (shiftedFiniteCutoffCoefficient M R j t) (shiftedFiniteCutoffCoefficient_measurable M R j t) zero_le_one
    (shiftedFiniteCutoffCoefficient_bound M R j t) (shiftedFiniteCutoffCoefficient_permutation M R j t)
    (fockTranslation b (t • Spatial.Analysis.momentumAxis j) u) n
  filter_upwards [ht,htM,hshift,hM] with Y ht htM hshift hM
  exact htM.trans (hshift.symm.trans
    ((congrArg (fun z : ℂ => shiftedFiniteCutoffCoefficient M R j t n Y • z) ht.symm).trans hM))

/-- The bounded coefficient quotient agrees with the literal vector quotient. -/
theorem finiteCutoffQuotientMap_apply (M : ℕ) (R : ℝ) (hR : 0 < R)
    (j : Fin 3) (t : ℝ) (u : BosonicFockSpace) :
    finiteCutoffQuotientMap M R hR j t u = (t : ℂ)⁻¹ •
      (shiftedFiniteConfigurationCutoffMap M R j t u-finiteConfigurationCutoffMap M R u) := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  change SpatialInteraction.physicalSector n (finiteCutoffQuotientMap M R hR j t u n) =
    SpatialInteraction.physicalSector n ((t : ℂ)⁻¹ •
      (shiftedFiniteConfigurationCutoffMap M R j t u n-finiteConfigurationCutoffMap M R u n))
  rw [map_smul,map_sub]
  apply Lp.ext
  have hq := fockSpatialMultiplier_ae (finiteCutoffQuotientCoefficient M R j t) (finiteCutoffQuotientCoefficient_measurable M R j t)
    (mul_nonneg (finiteCutoffDerivativeConstant_nonneg M) (inv_nonneg.mpr hR.le))
    (finiteCutoffQuotientCoefficient_bound M R hR j t) (finiteCutoffQuotientCoefficient_permutation M R j t) u n
  have hs := fockSpatialMultiplier_ae (shiftedFiniteCutoffCoefficient M R j t) (shiftedFiniteCutoffCoefficient_measurable M R j t) zero_le_one
    (shiftedFiniteCutoffCoefficient_bound M R j t) (shiftedFiniteCutoffCoefficient_permutation M R j t) u n
  have hm := fockSpatialMultiplier_ae (finiteCutoffCoefficient M R) (finiteCutoffCoefficient_measurable M R) zero_le_one
    (finiteCutoffCoefficient_bound M R) (finiteCutoffCoefficient_permutation M R) u n
  filter_upwards [hq,hs,hm,
    Lp.coeFn_smul (t : ℂ)⁻¹
      (SpatialInteraction.physicalSector n (shiftedFiniteConfigurationCutoffMap M R j t u n)-
        SpatialInteraction.physicalSector n (finiteConfigurationCutoffMap M R u n)),
    Lp.coeFn_sub (SpatialInteraction.physicalSector n (shiftedFiniteConfigurationCutoffMap M R j t u n))
      (SpatialInteraction.physicalSector n (finiteConfigurationCutoffMap M R u n))]
    with Y hq hs hm hsm hsub
  simp only [Pi.smul_apply,Pi.sub_apply] at hsm hsub
  simp only [finiteCutoffQuotientMap,shiftedFiniteConfigurationCutoffMap,
    finiteConfigurationCutoffMap] at hsm hsub ⊢
  rw [hsm,hsub,← hs,← hm,← hq]
  simp only [finiteCutoffQuotientCoefficient,smul_eq_mul]
  ring

/-- Exact difference-quotient product identity, including t=0. -/
theorem finiteConfigurationCutoffMap_slope (b : HilbertBasis J ℂ OneBoson)
    (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3) (t : ℝ) (u : BosonicFockSpace) :
    phononTranslationSlope b j t (finiteConfigurationCutoffMap M R u) =
      shiftedFiniteConfigurationCutoffMap M R j t (phononTranslationSlope b j t u)+
        finiteCutoffQuotientMap M R hR j t u := by
  rw [finiteCutoffQuotientMap_apply]
  change (t : ℂ)⁻¹ •
    (fockTranslation b (t • Spatial.Analysis.momentumAxis j) (finiteConfigurationCutoffMap M R u)-
      finiteConfigurationCutoffMap M R u) =
    shiftedFiniteConfigurationCutoffMap M R j t ((t : ℂ)⁻¹ •
      (fockTranslation b (t • Spatial.Analysis.momentumAxis j) u-u))+
    (t : ℂ)⁻¹ • (shiftedFiniteConfigurationCutoffMap M R j t u-finiteConfigurationCutoffMap M R u)
  rw [finiteConfigurationCutoffMap_translation]
  simp only [map_smul,map_sub]
  module

/-- Uniform contraction controls a moving vector while the coefficient
converges only strongly. No operator-norm continuity is needed. -/
private theorem shiftedFiniteCutoff_apply_tendsto (M : ℕ) (R : ℝ) (j : Fin 3)
    (v : ℝ → BosonicFockSpace) (v₀ : BosonicFockSpace)
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 v₀)) :
    Tendsto (fun t => shiftedFiniteConfigurationCutoffMap M R j t (v t)) (𝓝[≠] 0)
      (𝓝 (finiteConfigurationCutoffMap M R v₀)) := by
  have hz : Tendsto (fun t => shiftedFiniteConfigurationCutoffMap M R j t (v t-v₀))
      (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm _ (tendsto_iff_norm_sub_tendsto_zero.mp hv)
    intro t
    exact ((shiftedFiniteConfigurationCutoffMap M R j t).le_opNorm _).trans
      (by
        have h := mul_le_mul_of_nonneg_right
          (shiftedFiniteConfigurationCutoffMap_norm M R j t) (norm_nonneg (v t-v₀))
        simpa only [one_mul] using h)
  have h := hz.add (shiftedFiniteConfigurationCutoffMap_tendsto M R j v₀)
  simpa only [map_sub,sub_add_cancel,zero_add] using h

/-- The product belongs to the original maximal momentum domain, with
its exact cutoff derivative term and physical Fourier sign. -/
theorem finiteConfigurationCutoffMap_momentum (b : HilbertBasis J ℂ OneBoson)
    (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3)
    (u : (phononMomentum b j).domain) :
    ∃ hMu : finiteConfigurationCutoffMap M R u.val ∈ (phononMomentum b j).domain,
      phononMomentum b j ⟨finiteConfigurationCutoffMap M R u.val,hMu⟩ =
        finiteConfigurationCutoffMap M R (phononMomentum b j u)+
          Complex.I • finiteCutoffTranslationDerivativeMap M R hR j u.val := by
  have hv := (shiftedFiniteCutoff_apply_tendsto M R j _ _
    (phononTranslationSlope_tendsto b j u)).add
      (finiteCutoffQuotientMap_tendsto M R hR j u.val)
  have hv' : Tendsto (fun t => phononTranslationSlope b j t
      (finiteConfigurationCutoffMap M R u.val)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • finiteConfigurationCutoffMap M R (phononMomentum b j u)+
        finiteCutoffTranslationDerivativeMap M R hR j u.val)) := by
    simpa only [finiteConfigurationCutoffMap_slope b M R hR j,map_smul] using hv
  obtain ⟨hMu,he⟩ := phononTranslationSlope_limit_eq b j _ _ hv'
  refine ⟨hMu,?_⟩
  have hi := congrArg (fun z : BosonicFockSpace => Complex.I • z) he
  simpa only [smul_add,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] using hi.symm

end Spatial.Bosons

end
end

section

/-! Concrete configuration convolution for the common smooth core. Translation
acts first on the original ambient sector; symmetry is imposed on the kernel,
not on individual independent-coordinate translations. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

def configurationShiftBy (n : ℕ) (a Y : Coordinates n) : Coordinates n := Y-a

theorem configurationShiftBy_preserving (n : ℕ) (a : Coordinates n) :
    MeasurePreserving (configurationShiftBy n a) (sectorMeasure n) (sectorMeasure n) :=
  measurePreserving_pi (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))
    (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))
    (fun i => measurePreserving_sub_right volume (a i))

def configurationProductTranslation (n : ℕ) (a : Coordinates n) : AmbientSector n →ₗᵢ[ℂ] AmbientSector n :=
  Lp.compMeasurePreservingₗᵢ ℂ (configurationShiftBy n a) (configurationShiftBy_preserving n a)

theorem configurationProductTranslation_ae (n : ℕ) (a : Coordinates n) (u : AmbientSector n) :
    configurationProductTranslation n a u =ᵐ[sectorMeasure n] fun Y => u (Y-a) :=
  Lp.coeFn_compMeasurePreserving u (configurationShiftBy_preserving n a)

@[simp] theorem configurationProductTranslation_zero (n : ℕ) (u : AmbientSector n) :
    configurationProductTranslation n 0 u = u := by
  apply Lp.ext
  filter_upwards [configurationProductTranslation_ae n 0 u] with Y hY
  simpa only [sub_zero] using hY

theorem configurationProductTranslation_add (n : ℕ) (a c : Coordinates n) (u : AmbientSector n) :
    configurationProductTranslation n a (configurationProductTranslation n c u) =
      configurationProductTranslation n (a+c) u := by
  apply Lp.ext
  have hpull := (configurationShiftBy_preserving n a).quasiMeasurePreserving.ae
    (configurationProductTranslation_ae n c u)
  filter_upwards [configurationProductTranslation_ae n a (configurationProductTranslation n c u),
    hpull,configurationProductTranslation_ae n (a+c) u] with Y ha hc hac
  simp only [configurationShiftBy] at hc
  rw [ha,hc,hac]
  congr 1
  abel

theorem configurationProductTranslation_diagonal (n : ℕ) (a : Spatial.EuclideanSpace3)
    (u : AmbientSector n) :
    configurationProductTranslation n (fun _ => a) u = configurationTranslation n a u := rfl

theorem configurationProductTranslation_continuous (n : ℕ) (u : AmbientSector n) :
    Continuous (fun a : Coordinates n => configurationProductTranslation n a u) := by
  let : IsLocallyFiniteMeasure (sectorMeasure n) := by
    change IsLocallyFiniteMeasure (volume : Measure (Coordinates n))
    infer_instance
  let family : C(Coordinates n, C(Coordinates n, Coordinates n)) :=
    ContinuousMap.curry ⟨fun p => configurationShiftBy n p.1 p.2, continuous_snd.sub continuous_fst⟩
  exact continuous_const.compMeasurePreservingLp family.continuous
    (fun a => configurationShiftBy_preserving n a) ENNReal.ofNat_ne_top

/-- Actual vector convolution; no evaluation of an L² class is used in its definition. -/
def configurationConvolutionValue (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n)) (u : AmbientSector n) : AmbientSector n :=
  ∫ a, k a • configurationProductTranslation n a u ∂sectorMeasure n

theorem configurationConvolution_integrable (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (u : AmbientSector n) :
    Integrable (fun a => k a • configurationProductTranslation n a u) (sectorMeasure n) := by
  have ht := configurationProductTranslation_continuous n u
  apply ((L1.integrable_coeFn k).norm.mul_const ‖u‖).mono'
    ((Lp.stronglyMeasurable k).smul ht.stronglyMeasurable).aestronglyMeasurable
  exact Eventually.of_forall (fun a => by
    change ‖k a • configurationProductTranslation n a u‖ ≤ ‖k a‖ * ‖u‖
    rw [norm_smul,(configurationProductTranslation n a).norm_map])

theorem configurationConvolutionValue_norm (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (u : AmbientSector n) : ‖configurationConvolutionValue n k u‖ ≤ ‖k‖ * ‖u‖ := by
  calc
    _ ≤ ∫ a, ‖k a • configurationProductTranslation n a u‖ ∂sectorMeasure n :=
      norm_integral_le_integral_norm _
    _ = _ := by
      simp only [norm_smul,LinearIsometry.norm_map]
      rw [integral_mul_const,← L1.norm_eq_integral_norm]

def configurationConvolution (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n)) : AmbientSector n →L[ℂ] AmbientSector n :=
  LinearMap.mkContinuous
    { toFun := configurationConvolutionValue n k
      map_add' := by
        intro u v
        simp only [configurationConvolutionValue,map_add,smul_add]
        exact integral_add (configurationConvolution_integrable n k u) (configurationConvolution_integrable n k v)
      map_smul' := by
        intro c u
        simp only [configurationConvolutionValue,map_smul,smul_comm (k _) c]
        exact integral_smul c _ }
    ‖k‖ (configurationConvolutionValue_norm n k)

@[simp] theorem configurationConvolution_apply (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (u : AmbientSector n) : configurationConvolution n k u = configurationConvolutionValue n k u := rfl

theorem configurationConvolution_norm (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n)) :
    ‖configurationConvolution n k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (configurationConvolutionValue_norm n k)

/-- Translation commutation is established on actual L² classes and vector
integrals before restricting the convolution to symmetric sectors. -/
theorem configurationConvolution_translation (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (a : Coordinates n) (u : AmbientSector n) :
    configurationConvolution n k (configurationProductTranslation n a u) =
      configurationProductTranslation n a (configurationConvolution n k u) := by
  simp only [configurationConvolution_apply,configurationConvolutionValue]
  calc
    _ = ∫ c, configurationProductTranslation n a (k c • configurationProductTranslation n c u)
        ∂sectorMeasure n := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro c
      change k c • configurationProductTranslation n c (configurationProductTranslation n a u) =
        configurationProductTranslation n a (k c • configurationProductTranslation n c u)
      rw [map_smul,configurationProductTranslation_add,configurationProductTranslation_add,add_comm c a]
    _ = _ := (configurationProductTranslation n a).toContinuousLinearMap.integral_comp_comm
      (configurationConvolution_integrable n k u)

/-- The permutation acts on the translation parameter as well as the input. -/
theorem configurationProductTranslation_permutation (n : ℕ) (τ : Equiv.Perm (Fin n))
    (a : Coordinates n) (u : AmbientSector n) :
    permutationL2 n τ (configurationProductTranslation n (fun i => a (τ i)) u) =
      configurationProductTranslation n a (permutationL2 n τ u) := by
  apply Lp.ext
  have hleft := (coordinatePermutation_preserving n τ).quasiMeasurePreserving.ae
    (configurationProductTranslation_ae n (fun i => a (τ i)) u)
  have hright := (configurationShiftBy_preserving n a).quasiMeasurePreserving.ae
    (permutationL2_ae n τ u)
  filter_upwards [permutationL2_ae n τ (configurationProductTranslation n (fun i => a (τ i)) u),
    hleft,configurationProductTranslation_ae n a (permutationL2 n τ u),hright] with Y h₁ h₂ h₃ h₄
  simp only [configurationShiftBy,coordinatePermutation_eq] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  rfl

theorem configurationConvolution_permutation (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (hk : ∀ τ : Equiv.Perm (Fin n), (fun a => k (coordinatePermutation n τ a)) =ᵐ[sectorMeasure n] k)
    (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    permutationL2 n τ (configurationConvolution n k u) =
      configurationConvolution n k (permutationL2 n τ u) := by
  simp only [configurationConvolution_apply,configurationConvolutionValue]
  calc
    _ = ∫ a, permutationL2 n τ (k a • configurationProductTranslation n a u) ∂sectorMeasure n :=
      ((permutationL2 n τ).toContinuousLinearMap.integral_comp_comm
        (configurationConvolution_integrable n k u)).symm
    _ = ∫ a, permutationL2 n τ (k (coordinatePermutation n τ a) •
        configurationProductTranslation n (coordinatePermutation n τ a) u) ∂sectorMeasure n :=
      ((coordinatePermutation_preserving n τ).integral_comp'
        (fun a => permutationL2 n τ (k a • configurationProductTranslation n a u))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hk τ] with a ha
      change permutationL2 n τ (k (coordinatePermutation n τ a) •
        configurationProductTranslation n (coordinatePermutation n τ a) u) =
        k a • configurationProductTranslation n a (permutationL2 n τ u)
      rw [map_smul,ha,coordinatePermutation_eq,configurationProductTranslation_permutation]

/-- Symmetry is preserved by convolution with an actually symmetric L¹ kernel. -/
def configurationConvolutionFixed (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (hk : ∀ τ : Equiv.Perm (Fin n), (fun a => k (coordinatePermutation n τ a)) =ᵐ[sectorMeasure n] k) :
    kernelFixed (E := ℂ) n →L[ℂ] kernelFixed (E := ℂ) n := by
  let L := (configurationConvolution n k).comp (kernelFixed (E := ℂ) n).toSubmodule.subtypeL
  apply L.codRestrict (kernelFixed (E := ℂ) n).toSubmodule
  intro u
  apply (ordinaryKernelFixed_iff n _).mpr
  intro τ
  have hu := (ordinaryKernelFixed_iff n u.val).mp u.property τ
  exact (configurationConvolution_permutation n k hk τ u.val).trans
    (congrArg (configurationConvolution n k) hu)

/-- Uniform restriction to the original sectors, through the original scalar
vacuum adapter at n=0. -/
def sectorConfigurationConvolution (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (hk : ∀ τ : Equiv.Perm (Fin n), (fun a => k (coordinatePermutation n τ a)) =ᵐ[sectorMeasure n] k) :
    Sector n →L[ℂ] Sector n :=
  (ordinarySectorKernel n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((configurationConvolutionFixed n k hk).comp
      (ordinarySectorKernel n).toContinuousLinearEquiv.toContinuousLinearMap)

theorem sectorConfigurationConvolution_kernel (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (hk : ∀ τ : Equiv.Perm (Fin n), (fun a => k (coordinatePermutation n τ a)) =ᵐ[sectorMeasure n] k)
    (u : Sector n) :
    (ordinarySectorKernel n (sectorConfigurationConvolution n k hk u) : AmbientSector n) =
      configurationConvolution n k (ordinarySectorKernel n u : AmbientSector n) := by
  have h := (ordinarySectorKernel n).apply_symm_apply
    (configurationConvolutionFixed n k hk (ordinarySectorKernel n u))
  exact congrArg (fun v : kernelFixed (E := ℂ) n => (v : AmbientSector n)) h

theorem sectorConfigurationConvolution_norm (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (hk : ∀ τ : Equiv.Perm (Fin n), (fun a => k (coordinatePermutation n τ a)) =ᵐ[sectorMeasure n] k) :
    ‖sectorConfigurationConvolution n k hk‖ ≤ ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [← (ordinarySectorKernel n).norm_map (sectorConfigurationConvolution n k hk u)]
  change ‖(ordinarySectorKernel n (sectorConfigurationConvolution n k hk u) : AmbientSector n)‖ ≤ _
  rw [sectorConfigurationConvolution_kernel]
  exact (configurationConvolutionValue_norm n k _).trans_eq
    (congrArg (fun r : ℝ => ‖k‖*r) ((ordinarySectorKernel n).norm_map u))

end Spatial.Bosons

end
end
