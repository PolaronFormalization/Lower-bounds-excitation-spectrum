import ExcitationLowerBound.Center.Measure.CenterLiftObservableTonelli
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationDerivatives
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import StrongCoupling.Spatial.Interaction.GrossTransform.UniformFormBound

/-!
# Center Partition Graph Continuity
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
variable (m : ∀ n, Coordinates n → ℂ) (hm : ∀ n, Measurable (m n))
  (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n Y, ‖m n Y‖ ≤ C)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i))=m n Y)

private theorem configurationMultiplier_numberHalf_graph (u v : BosonicFockSpace)
    (huv : (u,v) ∈ (phononNumberPower (1/2)).graph) :
    (fockSpatialMultiplier m hm hC hb hp u,fockSpatialMultiplier m hm hC hb hp v) ∈
      (phononNumberPower (1/2)).graph := by
  obtain ⟨w,hw,hv⟩ := (phononNumberPower (1/2)).mem_graph_iff.mp huv
  obtain ⟨hMw,hact⟩ := fockSpatialMultiplier_numberHalf m hm hC hb hp w
  have hg := (phononNumberPower (1/2)).mem_graph ⟨fockSpatialMultiplier m hm hC hb hp w.val,hMw⟩
  rw [hact] at hg
  simpa only [hw,hv] using hg

private theorem configurationMultiplier_physicalNumberHalf_graph (U V : ElectronPhononSpace)
    (hUV : (U,V) ∈ (physicalNumberPower (1/2)).graph) :
    (amplify volume (fockSpatialMultiplier m hm hC hb hp) U,
      amplify volume (fockSpatialMultiplier m hm hC hb hp) V) ∈ (physicalNumberPower (1/2)).graph :=
  amplify_physicalNumberPower_graph _ _ (configurationMultiplier_numberHalf_graph m hm C hC hb hp) U V hUV

theorem configurationMultiplier_fullForm_mem (u : FreeFormDomain) :
    amplify volume (fockSpatialMultiplier m hm hC hb hp) u.val ∈ freeFormOperator.domain := by
  rw [freeForm_domain_intersection]
  refine ⟨freeMomentumModulus.mem_domain_of_mem_graph
    (amplify_freeMomentumModulus_graph _ ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩),?_⟩
  exact (physicalNumberPower (1/2)).mem_domain_of_mem_graph
    (configurationMultiplier_physicalNumberHalf_graph m hm C hC hb hp _ _
      ((physicalNumberPower (1/2)).mem_graph (uniformRootInput u)))

def configurationMultiplierFormInput (u : FreeFormDomain) : FreeFormDomain :=
  ⟨amplify volume (fockSpatialMultiplier m hm hC hb hp) u.val,
    configurationMultiplier_fullForm_mem m hm C hC hb hp u⟩

theorem configurationMultiplierFormInput_momentum (u : FreeFormDomain) :
    freeMomentumModulus ⟨(configurationMultiplierFormInput m hm C hC hb hp u).val,
      freeForm_momentum_mem (show freeFormOperator.domain from configurationMultiplierFormInput m hm C hC hb hp u)⟩=
    amplify volume (fockSpatialMultiplier m hm hC hb hp)
      (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) := by
  exact freeMomentumModulus.mem_graph_snd_inj (freeMomentumModulus.mem_graph _)
    (amplify_freeMomentumModulus_graph (fockSpatialMultiplier m hm hC hb hp)
      ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) rfl

theorem configurationMultiplierFormInput_numberHalf (u : FreeFormDomain) :
    physicalNumberPower (1/2) (uniformRootInput (configurationMultiplierFormInput m hm C hC hb hp u))=
      amplify volume (fockSpatialMultiplier m hm hC hb hp)
        (physicalNumberPower (1/2) (uniformRootInput u)) := by
  exact (physicalNumberPower (1/2)).mem_graph_snd_inj ((physicalNumberPower (1/2)).mem_graph _)
    (configurationMultiplier_physicalNumberHalf_graph m hm C hC hb hp _ _
      ((physicalNumberPower (1/2)).mem_graph (uniformRootInput u))) rfl

theorem configurationMultiplierFormInput_norm_le (u : FreeFormDomain) :
    ‖configurationMultiplierFormInput m hm C hC hb hp u‖ ≤ C*‖u‖ := by
  let A : ElectronPhononSpace →L[ℂ] ElectronPhononSpace := amplify volume (fockSpatialMultiplier m hm hC hb hp)
  have hA : ‖A‖ ≤ C := (amplify_norm_le volume _).trans (fockSpatialMultiplier_norm m hm hC hb hp)
  have hs (z : ElectronPhononSpace) : ‖A z‖^2 ≤ C^2*‖z‖^2 := by
    have hz := (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg z))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg z))).mpr hz
    nlinarith only [hsq]
  have hu := freeForm_norm_identity u
  have hv := freeForm_norm_identity (configurationMultiplierFormInput m hm C hC hb hp u)
  dsimp only at hu hv
  rw [← uniformRootInput_action u] at hu
  rw [← uniformRootInput_action (configurationMultiplierFormInput m hm C hC hb hp u)] at hv
  rw [configurationMultiplierFormInput_momentum,configurationMultiplierFormInput_numberHalf] at hv
  have hsv := hs u.val
  have hsp := hs (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩)
  have hsn := hs (physicalNumberPower (1/2) (uniformRootInput u))
  have hval : (configurationMultiplierFormInput m hm C hC hb hp u).val=A u.val := rfl
  rw [hval] at hv
  have hscaled := congrArg (fun x : ℝ => C^2*x) hu
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg u))).mp
  nlinarith only [hv,hscaled,hsv,hsp,hsn]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem fockSpatialMultiplier_sub
    (m₁ m₂ m₃ : ∀ n, Coordinates n → ℂ)
    (hm₁ : ∀ n, Measurable (m₁ n)) (hm₂ : ∀ n, Measurable (m₂ n)) (hm₃ : ∀ n, Measurable (m₃ n))
    (C₁ C₂ C₃ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hb₁ : ∀ n Y, ‖m₁ n Y‖ ≤ C₁) (hb₂ : ∀ n Y, ‖m₂ n Y‖ ≤ C₂) (hb₃ : ∀ n Y, ‖m₃ n Y‖ ≤ C₃)
    (hp₁ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₁ n (fun i => Y (τ i))=m₁ n Y)
    (hp₂ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₂ n (fun i => Y (τ i))=m₂ n Y)
    (hp₃ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₃ n (fun i => Y (τ i))=m₃ n Y)
    (hrel : ∀ n Y, m₃ n Y=m₁ n Y-m₂ n Y) (u : BosonicFockSpace) :
    fockSpatialMultiplier m₃ hm₃ hC₃ hb₃ hp₃ u =
      fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁ u-fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂ u := by
  apply lp.ext
  funext n
  change fockSpatialMultiplier m₃ hm₃ hC₃ hb₃ hp₃ u n =
    fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁ u n-fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂ u n
  apply (SpatialInteraction.physicalSector n).injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [fockSpatialMultiplier_ae m₁ hm₁ hC₁ hb₁ hp₁ u n,
    fockSpatialMultiplier_ae m₂ hm₂ hC₂ hb₂ hp₂ u n,
    fockSpatialMultiplier_ae m₃ hm₃ hC₃ hb₃ hp₃ u n,
    Lp.coeFn_sub (SpatialInteraction.physicalSector n (fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁ u n))
      (SpatialInteraction.physicalSector n (fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂ u n))] with Y h₁ h₂ h₃ hsub
  rw [hsub]
  change (SpatialInteraction.physicalSector n (fockSpatialMultiplier m₃ hm₃ hC₃ hb₃ hp₃ u n)) Y =
    (SpatialInteraction.physicalSector n (fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁ u n)) Y-
    (SpatialInteraction.physicalSector n (fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂ u n)) Y
  calc
    _ = m₃ n Y • (SpatialInteraction.physicalSector n (u n)) Y := h₃.symm
    _ = m₁ n Y • (SpatialInteraction.physicalSector n (u n)) Y-m₂ n Y • (SpatialInteraction.physicalSector n (u n)) Y := by rw [hrel,sub_smul]
    _ = _ := congrArg₂ (fun a b : ℂ => a-b) h₁ h₂

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationMultiplierFormInput_sub_norm
    (m₁ m₂ : ∀ n, Coordinates n → ℂ)
    (hm₁ : ∀ n, Measurable (m₁ n)) (hm₂ : ∀ n, Measurable (m₂ n))
    (C₁ C₂ D : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D)
    (hb₁ : ∀ n Y, ‖m₁ n Y‖ ≤ C₁) (hb₂ : ∀ n Y, ‖m₂ n Y‖ ≤ C₂)
    (hp₁ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₁ n (fun i => Y (τ i))=m₁ n Y)
    (hp₂ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₂ n (fun i => Y (τ i))=m₂ n Y)
    (hd : ∀ n Y, ‖m₁ n Y-m₂ n Y‖ ≤ D) (u : FreeFormDomain) :
    ‖configurationMultiplierFormInput m₁ hm₁ C₁ hC₁ hb₁ hp₁ u-
      configurationMultiplierFormInput m₂ hm₂ C₂ hC₂ hb₂ hp₂ u‖ ≤ D*‖u‖ := by
  let m₃ : ∀ n, Coordinates n → ℂ := fun n Y => m₁ n Y-m₂ n Y
  have hm₃ : ∀ n, Measurable (m₃ n) := fun n => (hm₁ n).sub (hm₂ n)
  have hp₃ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₃ n (fun i => Y (τ i))=m₃ n Y := by
    intro n τ Y
    dsimp only [m₃]
    rw [hp₁,hp₂]
  have hF := fockSpatialMultiplier_sub m₁ m₂ m₃ hm₁ hm₂ hm₃ C₁ C₂ D hC₁ hC₂ hD hb₁ hb₂ hd hp₁ hp₂ hp₃ (fun _ _ => rfl)
  have he : configurationMultiplierFormInput m₃ hm₃ D hD hd hp₃ u =
      configurationMultiplierFormInput m₁ hm₁ C₁ hC₁ hb₁ hp₁ u-
      configurationMultiplierFormInput m₂ hm₂ C₂ hC₂ hb₂ hp₂ u := by
    apply Subtype.ext
    change amplify volume (fockSpatialMultiplier m₃ hm₃ hD hd hp₃) u.val =
      amplify volume (fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁) u.val-
      amplify volume (fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂) u.val
    apply Lp.ext
    filter_upwards [amplify_ae volume (fockSpatialMultiplier m₃ hm₃ hD hd hp₃) u.val,
      amplify_ae volume (fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁) u.val,
      amplify_ae volume (fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂) u.val,
      Lp.coeFn_sub (amplify volume (fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁) u.val)
        (amplify volume (fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂) u.val)] with x h₃ h₁ h₂ hsub
    rw [hsub]
    change (amplify volume (fockSpatialMultiplier m₃ hm₃ hD hd hp₃) u.val) x =
      (amplify volume (fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁) u.val) x-
      (amplify volume (fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂) u.val) x
    exact h₃.trans ((hF (u.val x)).trans (congrArg₂ (fun a b : BosonicFockSpace => a-b) h₁.symm h₂.symm))
  rw [←he]
  exact configurationMultiplierFormInput_norm_le m₃ hm₃ D hD hd hp₃ u

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationMultiplierFormInput_lipschitz {X : Type*} [PseudoMetricSpace X]
    (m : X → ∀ n, Coordinates n → ℂ) (hm : ∀ q n, Measurable (m q n))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ q n Y, ‖m q n Y‖ ≤ C)
    (hp : ∀ q n (τ : Equiv.Perm (Fin n)) Y, m q n (fun i => Y (τ i))=m q n Y)
    (D : ℝ≥0) (hd : ∀ q r n Y, ‖m q n Y-m r n Y‖ ≤ (D:ℝ)*dist q r)
    (u : FreeFormDomain) :
    LipschitzWith ⟨(D:ℝ)*‖u‖,mul_nonneg D.coe_nonneg (norm_nonneg u)⟩
      (fun q => configurationMultiplierFormInput (m q) (hm q) C hC (hb q) (hp q) u) := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  rw [dist_eq_norm]
  change ‖configurationMultiplierFormInput (m q) (hm q) C hC (hb q) (hp q) u-
      configurationMultiplierFormInput (m r) (hm r) C hC (hb r) (hp r) u‖ ≤
    ((D:ℝ)*‖u‖)*dist q r
  have hbound := configurationMultiplierFormInput_sub_norm (m q) (m r) (hm q) (hm r)
    C C ((D:ℝ)*dist q r) hC hC (mul_nonneg D.coe_nonneg dist_nonneg)
    (hb q) (hb r) (hp q) (hp r) (hd q r) u
  exact hbound.trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem exists_electronLocalizationProfile_lipschitz :
    ∃ D : ℝ≥0, LipschitzWith D electronLocalizationProfile := by
  have hc : Continuous (fderiv ℝ electronLocalizationProfile) :=
    (electronLocalizationProfile_contDiff.of_le (by simp) : ContDiff ℝ 1 electronLocalizationProfile).continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := (electronLocalizationProfile_hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hc
  refine ⟨⟨max B 0,le_max_right _ _⟩,lipschitzWith_of_nnNorm_fderiv_le
    (electronLocalizationProfile_contDiff.differentiable (by simp)) ?_⟩
  intro x
  have hb : ‖fderiv ℝ electronLocalizationProfile x‖ ≤ max B 0 := (hB x).trans (le_max_left _ _)
  exact_mod_cast hb

/-- The source compact profile, evaluated at the actual Borel collective center. -/
def centerPartitionCoefficient (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (n : ℕ) (Y : Coordinates n) : ℝ :=
  electronLocalizationCoefficient L q (collectiveCenter (scaledEmpiricalConfigurationMeasure α Y))

theorem centerPartitionCoefficient_measurable (α L : ℝ) (q : Spatial.EuclideanSpace3) (n : ℕ) :
    Measurable (fun Y : Coordinates n => centerPartitionCoefficient α L q n Y) := by
  unfold centerPartitionCoefficient electronLocalizationCoefficient scaledEmpiricalConfigurationMeasure
  have hB := measurable_canonicalEmpiricalCenter α n
  have hshift : Measurable (fun Y : Coordinates n => L⁻¹ •
      (collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y)-q)) :=
    (hB.sub measurable_const).const_smul L⁻¹
  exact measurable_const.mul (electronLocalizationProfile_contDiff.continuous.measurable.comp hshift)

theorem centerPartitionCoefficient_permutation (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    centerPartitionCoefficient α L q n (fun i => Y (τ i))=centerPartitionCoefficient α L q n Y := by
  unfold centerPartitionCoefficient scaledEmpiricalConfigurationMeasure
  rw [show (fun i => Y (τ i))=Y ∘ τ from rfl,empiricalConfigurationMeasure_permutation]

theorem centerPartitionCoefficient_integral_sq (α L : ℝ) (hL : 0 < L) (n : ℕ) (Y : Coordinates n) :
    (∫ q : Spatial.EuclideanSpace3, centerPartitionCoefficient α L q n Y^2)=1 :=
  electronLocalizationCoefficient_integral_sq L hL _

theorem exists_centerPartitionCoefficient_bounds (α L : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    (∀ q n Y, |centerPartitionCoefficient α L q n Y| ≤ C) ∧
    (∀ q r n Y, |centerPartitionCoefficient α L q n Y-centerPartitionCoefficient α L r n Y| ≤ D*dist q r) := by
  obtain ⟨B,hB,hbound⟩ := exists_electronLocalizationProfile_bound
  obtain ⟨K,hK⟩ := exists_electronLocalizationProfile_lipschitz
  refine ⟨|dilationAmplitude L| *B,|dilationAmplitude L| *(K:ℝ)*|L⁻¹|,
    mul_nonneg (abs_nonneg _) hB,by positivity,?_,?_⟩
  · intro q n Y
    unfold centerPartitionCoefficient electronLocalizationCoefficient
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)
  · intro q r n Y
    let b := collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)
    have he : centerPartitionCoefficient α L q n Y-centerPartitionCoefficient α L r n Y =
        dilationAmplitude L*(electronLocalizationProfile (L⁻¹ • (b-q))-electronLocalizationProfile (L⁻¹ • (b-r))) := by
      unfold centerPartitionCoefficient electronLocalizationCoefficient
      dsimp only [b]
      ring
    rw [he,abs_mul]
    have hb := hK.dist_le_mul (L⁻¹ • (b-q)) (L⁻¹ • (b-r))
    rw [Real.dist_eq,dist_smul₀,Real.norm_eq_abs,dist_sub_left] at hb
    have ht := mul_le_mul_of_nonneg_left hb (abs_nonneg (dilationAmplitude L))
    exact ht.trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n Y, |a n Y| ≤ C)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
def boundedRealConfigurationMultiplier : BosonicFockSpace →L[ℂ] BosonicFockSpace := fockSpatialMultiplier (fun n Y => (a n Y:ℂ))
  (fun n => Complex.continuous_ofReal.measurable.comp (ha n)) hC
  (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
  (fun n τ Y => congrArg Complex.ofReal (hp n τ Y))

theorem fockSpatialMultiplier_real_eq_boundedFockAction :
    (boundedRealConfigurationMultiplier a ha C hC hb hp)=SpatialInteraction.boundedFockAction a ha C hC hb hp := by
  apply configurationMultiplier_kernel_unique a
  · intro u n
    exact (fockSpatialMultiplier_ae _ _ _ _ _ u n).symm
  · intro u n
    exact (SpatialInteraction.boundedFockAction_ae a ha C hC hb hp u n).symm

theorem jointConfigurationKernel_fockSpatialMultiplier_real (u : ElectronPhononSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      jointConfigurationKernel (amplify volume (boundedRealConfigurationMultiplier a ha C hC hb hp) u) n Y=
        (a n Y:ℂ) • jointConfigurationKernel u n Y := by
  rw [fockSpatialMultiplier_real_eq_boundedFockAction a ha C hC hb hp]
  exact (jointConfigurationKernel_boundedFockAction_ae a ha C hC hb hp u n).symm

theorem fockSpatialMultiplier_real_norm_sq_law (u : ElectronPhononSpace) :
    ‖amplify volume (boundedRealConfigurationMultiplier a ha C hC hb hp) u‖^2 = ∫ c, (a c.1 c.2)^2 ∂jointConfigurationMeasure u := by
  let V : ElectronPhononSpace := amplify volume (boundedRealConfigurationMultiplier a ha C hC hb hp) u
  have hf : Measurable (fun c : JointConfiguration => (a c.1 c.2)^2) :=
    (jointConfiguration_measurable _ ha).pow_const 2
  have hb2 (c : JointConfiguration) : |(a c.1 c.2)^2| ≤ C^2 := by
    rw [abs_pow]
    exact (sq_le_sq₀ (abs_nonneg _) hC).mpr (hb c.1 c.2)
  rw [jointConfigurationMeasure_integral u _ hf (C^2) hb2]
  calc
    _ = ‖electronBosonUnitary.symm V‖^2 := ((electronBosonUnitary.symm).norm_map V).symm ▸ rfl
    _ = ∑' n, ‖(electronBosonUnitary.symm V) n‖^2 := lp_norm_sq _
    _ = _ := by
      apply tsum_congr
      intro n
      rw [←jointConfigurationKernel_norm V n,l2_norm_sq (𝕜 := ℂ)]
      apply integral_congr_ae
      filter_upwards [jointConfigurationKernel_fockSpatialMultiplier_real a ha C hC hb hp u n] with Y hY
      change ‖jointConfigurationKernel V n Y‖^2 = _
      rw [hY,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
      ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

def centerPartitionUniformBound (α L : ℝ) : ℝ :=
  Classical.choose (exists_centerPartitionCoefficient_bounds α L)

def centerPartitionSlopeBound (α L : ℝ) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_centerPartitionCoefficient_bounds α L))

theorem centerPartition_bounds (α L : ℝ) :
    0 ≤ centerPartitionUniformBound α L ∧ 0 ≤ centerPartitionSlopeBound α L ∧
    (∀ q n Y, |centerPartitionCoefficient α L q n Y| ≤ centerPartitionUniformBound α L) ∧
    (∀ q r n Y, |centerPartitionCoefficient α L q n Y-centerPartitionCoefficient α L r n Y| ≤
      centerPartitionSlopeBound α L*dist q r) :=
  Classical.choose_spec (Classical.choose_spec (exists_centerPartitionCoefficient_bounds α L))

def centerPartitionMultiplier (α L : ℝ) (q : Spatial.EuclideanSpace3) :
    ElectronPhononSpace →L[ℂ] ElectronPhononSpace :=
  amplify volume (fockSpatialMultiplier (fun n Y => (centerPartitionCoefficient α L q n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (centerPartitionCoefficient_measurable α L q n))
    (centerPartition_bounds α L).1
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using (centerPartition_bounds α L).2.2.1 q n Y)
    (fun n τ Y => congrArg Complex.ofReal (centerPartitionCoefficient_permutation α L q n τ Y)))

def centerPartitionFormInput (α L : ℝ) (q : Spatial.EuclideanSpace3) (u : FreeFormDomain) : FreeFormDomain :=
  configurationMultiplierFormInput (fun n Y => (centerPartitionCoefficient α L q n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (centerPartitionCoefficient_measurable α L q n))
    (centerPartitionUniformBound α L) (centerPartition_bounds α L).1
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using (centerPartition_bounds α L).2.2.1 q n Y)
    (fun n τ Y => congrArg Complex.ofReal (centerPartitionCoefficient_permutation α L q n τ Y)) u

theorem centerPartitionFormInput_val (α L : ℝ) (q : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    (centerPartitionFormInput α L q u).val=centerPartitionMultiplier α L q u.val := rfl

theorem centerPartitionFormInput_lipschitz (α L : ℝ) (u : FreeFormDomain) :
    LipschitzWith ⟨centerPartitionSlopeBound α L*‖u‖,
      mul_nonneg (centerPartition_bounds α L).2.1 (norm_nonneg u)⟩
      (fun q => centerPartitionFormInput α L q u) := by
  have hd (q r : Spatial.EuclideanSpace3) (n : ℕ) (Y : Coordinates n) :
      ‖(centerPartitionCoefficient α L q n Y:ℂ)-(centerPartitionCoefficient α L r n Y:ℂ)‖ ≤
        centerPartitionSlopeBound α L*dist q r := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (centerPartition_bounds α L).2.2.2 q r n Y
  exact configurationMultiplierFormInput_lipschitz
    (fun q n Y => (centerPartitionCoefficient α L q n Y:ℂ))
    (fun q n => Complex.continuous_ofReal.measurable.comp (centerPartitionCoefficient_measurable α L q n))
    (centerPartitionUniformBound α L) (centerPartition_bounds α L).1
    (fun q n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using (centerPartition_bounds α L).2.2.1 q n Y)
    (fun q n τ Y => congrArg Complex.ofReal (centerPartitionCoefficient_permutation α L q n τ Y))
    ⟨centerPartitionSlopeBound α L,(centerPartition_bounds α L).2.1⟩ hd u

theorem centerPartitionFormInput_graph_continuous (α L : ℝ) (u : FreeFormDomain) :
    Continuous (fun q => centerPartitionFormInput α L q u) :=
  (centerPartitionFormInput_lipschitz α L u).continuous

theorem centerPartitionFormInput_original_kernel (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (u : FreeFormDomain) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n, jointConfigurationKernel (centerPartitionFormInput α L q u).val n Y=
      (centerPartitionCoefficient α L q n Y:ℂ) • jointConfigurationKernel u.val n Y :=
  jointConfigurationKernel_fockSpatialMultiplier_real (centerPartitionCoefficient α L q)
    (centerPartitionCoefficient_measurable α L q) (centerPartitionUniformBound α L)
    (centerPartition_bounds α L).1 ((centerPartition_bounds α L).2.2.1 q)
    (centerPartitionCoefficient_permutation α L q) u.val n

end Spatial.Analysis

end
end
