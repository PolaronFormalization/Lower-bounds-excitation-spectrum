import ExcitationLowerBound.Concentration.FiberOrbitConcentration
import ExcitationLowerBound.Tube.Partition.FiberDensityPartitionCutoff
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs

/-!
# Fiber Exterior Gap
-/

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

theorem fullSpacePhysicalForm_real_smul (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : FreeFormDomain) :
    (fullSpacePhysicalForm α hα
      (show freeFormOperator.domain from ((c:ℂ) • u))
      (show freeFormOperator.domain from ((c:ℂ) • u))).re =
      c^2*(fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re := by
  let v : freeFormOperator.domain := u
  change (fullSpacePhysicalForm α hα ((c:ℂ) • v) ((c:ℂ) • v)).re = _
  have he : fullSpacePhysicalForm α hα ((c:ℂ) • v) ((c:ℂ) • v) =
      ((c:ℂ)*(c:ℂ))*fullSpacePhysicalForm α hα v v := by
    simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,Complex.conj_ofReal]
    ring
  rw [he]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_mul]
  dsimp only [v]
  ring

theorem freeFormDomain_scalar_val (c : ℂ) (u : FreeFormDomain) :
    (c • u).val = c • u.val := rfl

theorem freeFormDomain_normalized_val_norm (u : FreeFormDomain) (hu : u.val ≠ 0) :
    ‖(((‖u.val‖⁻¹:ℝ):ℂ) • u).val‖ = 1 := by
  rw [freeFormDomain_scalar_val,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem fullSpacePhysicalForm_normalization (α : ℝ) (hα : 1 ≤ α)
    (u : FreeFormDomain) (hu : u.val ≠ 0) :
    (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re = ‖u.val‖^2*
      (fullSpacePhysicalForm α hα
        (show freeFormOperator.domain from (((‖u.val‖⁻¹:ℝ):ℂ) • u))
        (show freeFormOperator.domain from (((‖u.val‖⁻¹:ℝ):ℂ) • u))).re := by
  rw [fullSpacePhysicalForm_real_smul]
  have hn := norm_ne_zero_iff.mpr hu
  field_simp [hn]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

def exteriorGapSize (C : ℝ) : ℝ := (4*C)^(-4:ℝ)
def exteriorGapThreshold (C : ℝ) : ℝ := (4*C)^29

theorem exteriorGap_rates (C : ℝ) (hC : 1 ≤ C) :
    0 < exteriorGapSize C ∧ exteriorGapSize C ≤ 1 ∧ 1 ≤ exteriorGapThreshold C ∧
    ∀ α : ℝ, exteriorGapThreshold C ≤ α →
      C*((exteriorGapSize C)^(1/4:ℝ)+α^(-1/29:ℝ)) ≤ 1/2 := by
  have hx : 1 ≤ 4*C := by linarith only [hC]
  have hxp : 0 < 4*C := zero_lt_one.trans_le hx
  have hA : 1 ≤ exteriorGapThreshold C := one_le_pow₀ hx
  refine ⟨Real.rpow_pos_of_pos hxp _,Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num),hA,?_⟩
  intro α hα
  have hg : (exteriorGapSize C)^(1/4:ℝ) = (4*C)⁻¹ := by
    rw [exteriorGapSize,←Real.rpow_mul hxp.le]
    norm_num [Real.rpow_neg_one]
  have hAp : 0 < exteriorGapThreshold C := zero_lt_one.trans_le hA
  have hAr : (exteriorGapThreshold C)^(-1/29:ℝ) = (4*C)⁻¹ := by
    rw [exteriorGapThreshold,←Real.rpow_natCast,←Real.rpow_mul hxp.le]
    norm_num [Real.rpow_neg_one]
  have ha := Real.rpow_le_rpow_of_nonpos hAp hα (show (-1/29:ℝ) ≤ 0 by norm_num)
  rw [hAr] at ha
  rw [hg]
  have hc : C*((4*C)⁻¹+(4*C)⁻¹)=1/2 := by
    field_simp [hxp.ne']
    ring
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) (zero_le_one.trans hC)).trans_eq hc

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis
open Spatial.Bosons
variable {I : Type*}

theorem fullSpaceExteriorGap_normalized (B : HilbertBasis I ℂ OneBoson)
    (C₀ r : ℝ) (hC₀ : 0 ≤ C₀) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : ℝ) (hα : 1 ≤ α), exteriorGapThreshold C ≤ α →
      ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (∀ n : ℕ, C₀*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n u.val = 0) →
      JointConfigurationSupported u.val
        {c | r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} →
      StrongCoupling.Pekar.massEnergy 1+exteriorGapSize C ≤
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
          (show freeFormOperator.domain from u)).re := by
  obtain ⟨Cδ,hCδ,hconc⟩ := fullSpaceOrbitConcentration B C₀ (r/2) hC₀ (by positivity)
  let C := max 1 Cδ
  have hC : 1 ≤ C := le_max_left _ _
  have hCδC : Cδ ≤ C := le_max_right _ _
  have hrates := exteriorGap_rates C hC
  refine ⟨C,hC,?_⟩
  intro α hα hA u hunit hwindow hsupport
  let := jointConfigurationMeasure_isProbability u.val hunit
  have hs : MeasurableSet {c | r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} :=
    (empiricalOrbitDistance_measurable α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) measurableSet_Ici
  have hAE := jointConfigurationSupported_ae u.val _ hs hsupport
  have hset : {c | r/2 < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} =ᵐ[jointConfigurationMeasure u.val] univ := by
    filter_upwards [hAE] with c hc
    constructor
    · intro _; trivial
    · intro _
      change r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c at hc
      change r/2 < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c
      linarith only [hc,hr]
  have hprob : (jointConfigurationMeasure u.val).real
      {c | r/2 < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} = 1 :=
    (measureReal_congr hset).trans probReal_univ
  by_contra hlow
  have he : (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+exteriorGapSize C := (lt_of_not_ge hlow).le
  have hp := hconc α hα (exteriorGapSize C) hrates.1.le hrates.2.1 u hunit hwindow he
  rw [hprob] at hp
  have hlarge := hrates.2.2.2 α hA
  have hsc := mul_le_mul_of_nonneg_right hCδC (add_nonneg (Real.rpow_nonneg hrates.1.le (1/4:ℝ)) (Real.rpow_nonneg (zero_le_one.trans hα) (-1/29:ℝ)))
  linarith only [hp,hlarge,hsc]

theorem fullSpaceExteriorGap (B : HilbertBasis I ℂ OneBoson)
    (C₀ r : ℝ) (hC₀ : 0 ≤ C₀) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : ℝ) (hα : 1 ≤ α), exteriorGapThreshold C ≤ α →
      ∀ (u : FreeFormDomain),
      (∀ n : ℕ, C₀*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n u.val = 0) →
      JointConfigurationSupported u.val
        {c | r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} →
      (StrongCoupling.Pekar.massEnergy 1+exteriorGapSize C)*‖u.val‖^2 ≤
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
          (show freeFormOperator.domain from u)).re := by
  obtain ⟨C,hC,hgap⟩ := fullSpaceExteriorGap_normalized B C₀ r hC₀ hr
  refine ⟨C,hC,?_⟩
  intro α hα hA u hwindow hsupport
  by_cases hu : u.val = 0
  · have hz : (show freeFormOperator.domain from u)=0 := Subtype.ext hu
    have hform0 : fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)=0 := by
      rw [hz,map_zero]
    rw [hu,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,hform0,Complex.zero_re]
  · let v : FreeFormDomain := (((‖u.val‖⁻¹:ℝ):ℂ) • u)
    have hvnorm : ‖v.val‖=1 := freeFormDomain_normalized_val_norm u hu
    have hvwindow : ∀ n : ℕ, C₀*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n v.val=0 := by
      intro n hn
      change bochnerCoordinate volume Sector n ((((‖u.val‖⁻¹:ℝ):ℂ)) • u.val)=0
      rw [map_smul,hwindow n hn,smul_zero]
    have hvsupport : JointConfigurationSupported v.val
        {c | r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} :=
      jointConfigurationSupported_smul _ u.val _ hsupport
    have he := hgap α hα hA v hvnorm hvwindow hvsupport
    rw [fullSpacePhysicalForm_normalization α hα u hu]
    calc
      _ = ‖u.val‖^2*(StrongCoupling.Pekar.massEnergy 1+exteriorGapSize C) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg ‖u.val‖)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

theorem fiberFormDomain_normalized_val_norm (b : HilbertBasis J ℂ OneBoson)
    (u : (jointMomentumNumber b).domain) (hu : u.val ≠ 0) :
    ‖(((‖u.val‖⁻¹:ℝ):ℂ) • u).val‖=1 := by
  change ‖((‖u.val‖⁻¹:ℝ):ℂ) • u.val‖=1
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem zeroMomentumPhysicalForm_real_smul (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (c : ℝ) (u : (jointMomentumNumber b).domain) :
    (zeroMomentumPhysicalForm b α ha ((c:ℂ) • u) ((c:ℂ) • u)).re=
      c^2*(zeroMomentumPhysicalForm b α ha u u).re := by
  have he : zeroMomentumPhysicalForm b α ha ((c:ℂ) • u) ((c:ℂ) • u)=
      ((c:ℂ)*(c:ℂ))*zeroMomentumPhysicalForm b α ha u u := by
    simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,Complex.conj_ofReal]
    ring
  rw [he]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_mul]
  ring

theorem zeroMomentumPhysicalForm_normalization (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (u : (jointMomentumNumber b).domain) (hu : u.val ≠ 0) :
    (zeroMomentumPhysicalForm b α ha u u).re=‖u.val‖^2*
      (zeroMomentumPhysicalForm b α ha (((‖u.val‖⁻¹:ℝ):ℂ) • u)
        (((‖u.val‖⁻¹:ℝ):ℂ) • u)).re := by
  rw [zeroMomentumPhysicalForm_real_smul]
  have hn := norm_ne_zero_iff.mpr hu
  field_simp [hn]

end Spatial.Analysis

end
end

section

/-!
# Exterior energy gap in the fiber

Fix a small energy excess using the concentration constant at half the
exterior radius. At large coupling the probability of leaving the smaller
tube is then strictly less than one, excluding normalized states supported
in the exterior of the original tube.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Choose a single energy excess before taking the coupling large. -/
private theorem exists_exterior_gap_parameters (C : ℝ) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ᶠ α : ℝ in atTop, C * (Real.sqrt ε + α ^ (-2 / 29 : ℝ)) < 1 := by
  let ε := min (1 / 2) (((4 * C)⁻¹) ^ 2)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hs : C * Real.sqrt ε ≤ 1 / 4 := by
    have h := Real.sqrt_le_sqrt (show ε ≤ ((4 * C)⁻¹) ^ 2 from min_le_right _ _)
    rw [Real.sqrt_sq (by positivity)] at h
    exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (by field_simp)
  have hdecay : Tendsto (fun α : ℝ => α ^ (-2 / 29 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < (2:ℝ)/29)
  have hlim : Tendsto (fun α : ℝ => C * α ^ (-2 / 29 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul C
  refine ⟨ε, hε, min_le_left _ _, ?_⟩
  filter_upwards [(tendsto_order.mp hlim).2 (1 / 3) (by norm_num)] with α hα
  change C * α ^ (-2 / 29 : ℝ) < 1 / 3 at hα
  linarith only [hs, hα]

/-- The quantitative orbit bound yields a uniform gap for normalized states. -/
theorem fiberExteriorGap_normalized (b : HilbertBasis J ℂ OneBoson)
    (C0 r : ℝ) (hC0 : 0 < C0) (hr : 0 < r) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧ ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      ∀ u : (jointMomentumNumber b).domain, ‖u.val‖=1 →
      cutoff Sector ⌊C0*α^2⌋₊ u.val=u.val →
      FiberConfigurationSupported u.val
        {c | r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} →
      StrongCoupling.Pekar.massEnergy 1+ε ≤ (zeroMomentumPhysicalForm b α ha u u).re := by
  obtain ⟨C, A, hC, hA, hconc⟩ := quantitativeFiberOrbitConcentration b C0 (r / 2) hC0 (by positivity)
  obtain ⟨ε, hε, hε', hlim⟩ := exists_exterior_gap_parameters C hC
  obtain ⟨a, ha⟩ := eventually_atTop.1 hlim
  refine ⟨ε, max A a, hε, hA.trans (le_max_left _ _), ?_⟩
  intro α hα hlarge u hu hcut hsupp
  let := fiberConfigurationMeasure_isProbability u.val hu
  have hs : MeasurableSet {c | r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} :=
    (empiricalOrbitDistance_measurable α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) measurableSet_Ici
  have hAE := fiberConfigurationSupported_ae u.val _ hs hsupp
  have hset : {c | r / 2 < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c}
      =ᵐ[fiberConfigurationMeasure u.val] univ := by
    filter_upwards [hAE] with c hc
    exact iff_of_true (lt_of_lt_of_le (half_lt_self hr) hc) (mem_univ _)
  have hprob : (fiberConfigurationMeasure u.val).real
      {c | r / 2 < empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} = 1 :=
    (measureReal_congr hset).trans probReal_univ
  by_contra! hlow
  have hp := hconc α hα ((le_max_left _ _).trans hlarge) ε hε.le hε' u hu hcut hlow.le
  rw [hprob] at hp
  exact (not_le_of_gt (ha α ((le_max_right _ _).trans hlarge))) hp

/-- Homogeneous exterior gap, including the zero vector. -/
theorem fiberExteriorGap (b : HilbertBasis J ℂ OneBoson)
    (C0 r : ℝ) (hC0 : 0 < C0) (hr : 0 < r) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧ ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      ∀ u : (jointMomentumNumber b).domain,
      cutoff Sector ⌊C0*α^2⌋₊ u.val=u.val →
      FiberConfigurationSupported u.val
        {c | r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} →
      (StrongCoupling.Pekar.massEnergy 1+ε)*‖u.val‖^2 ≤ (zeroMomentumPhysicalForm b α ha u u).re := by
  obtain ⟨ε,A,hε,hA,hgap⟩ := fiberExteriorGap_normalized b C0 r hC0 hr
  refine ⟨ε,A,hε,hA,?_⟩
  intro α ha hlarge u hcut hsupp
  by_cases hu : u.val=0
  · have hz : u=0 := Subtype.ext hu
    rw [hz,map_zero,Complex.zero_re]
    simp
  · let v : (jointMomentumNumber b).domain := (((‖u.val‖⁻¹:ℝ):ℂ) • u)
    have hvnorm : ‖v.val‖=1 := fiberFormDomain_normalized_val_norm b u hu
    have hvcut : cutoff Sector ⌊C0*α^2⌋₊ v.val=v.val := by
      change cutoff Sector ⌊C0*α^2⌋₊ (((‖u.val‖⁻¹:ℝ):ℂ) • u.val)=_
      rw [map_smul,hcut]
      rfl
    have hvsupp : FiberConfigurationSupported v.val
        {c | r ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} :=
      fiberConfigurationSupported_smul _ u.val _ hsupp
    have he := hgap α ha hlarge v hvnorm hvcut hvsupp
    rw [zeroMomentumPhysicalForm_normalization b α ha u hu]
    calc
      _ = ‖u.val‖^2*(StrongCoupling.Pekar.massEnergy 1+ε) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg ‖u.val‖)

end Spatial.Analysis

end
end
