import ExcitationLowerBound.Coherent.Measure.CoherentFieldEnergyStability
import ExcitationLowerBound.Coherent.Measure.CoherentLawExpectations
import ExcitationLowerBound.Coherent.Ordering.CoherentKernelIntegrability
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Basic

/-!
# Coherent Weighted Electron Forms
-/

section

/-! Higher moments required by the retained-energy budget, using the verified
finite Gaussian identity and the actual hard occupation cutoff. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem finiteCoherentExpansion_radial_resolution_scaled {d : ℕ}
    (m : ℕ) (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2)^m * ‖finiteCoherentExpansion F v (α • z)‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2)^m * ‖finiteCoherentExpansion F v (α • z)‖^2) =
        ((α^2)^m)⁻¹ * ∑ h ∈ F, (∏ l ∈ Finset.range m, (gaussianOccupationMass h+l)) * ‖v h‖^2 := by
  let f (w : Fin d → ℂ) : ℝ := (∑ j, ‖w j‖^2)^m * ‖finiteCoherentExpansion F v w‖^2
  let g (z : Fin d → ℂ) : ℝ := (∑ j, ‖z j‖^2)^m * ‖finiteCoherentExpansion F v (α • z)‖^2
  have hA : (α^2)^m ≠ 0 := pow_ne_zero m (pow_ne_zero 2 hα.ne')
  have hb := finiteCoherentExpansion_radial_moments m F v
  have hs (z : Fin d → ℂ) : (∑ j, ‖(α • z) j‖^2) = α^2 * (∑ j, ‖z j‖^2) := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [Finset.mul_sum]
  have he (z : Fin d → ℂ) : f (α • z) = (α^2)^m * g z := by
    change (∑ j, ‖(α • z) j‖^2)^m * ‖finiteCoherentExpansion F v (α • z)‖^2 =
      (α^2)^m * ((∑ j, ‖z j‖^2)^m * ‖finiteCoherentExpansion F v (α • z)‖^2)
    rw [hs,mul_pow,mul_assoc]
  have hi := (integrable_comp_smul_iff volume f hα.ne').mpr hb.1
  have hg : Integrable g volume := by
    have hh := hi.const_mul ((α^2)^m)⁻¹
    convert hh using 1
    funext z
    rw [he,← mul_assoc,inv_mul_cancel₀ hA,one_mul]
  refine ⟨hg,?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,smul_eq_mul] at hdil
  have hres : (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, f (α • z)) =
      ∑ h ∈ F, (∏ l ∈ Finset.range m, (gaussianOccupationMass h+l)) * ‖v h‖^2 := by
    rw [hdil,hb.2,div_pow,pow_mul]
    have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
    have ha : (α^2)^d ≠ 0 := pow_ne_zero d (pow_ne_zero 2 hα.ne')
    field_simp
  simp_rw [he] at hres
  rw [integral_const_mul] at hres
  calc
    _ = ((α^2)^m)⁻¹ * ((α^2/Real.pi)^d * ((α^2)^m * ∫ z : Fin d → ℂ, g z)) := by
      rw [← mul_assoc,← mul_assoc]
      field_simp; rfl
    _ = _ := by rw [hres]

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem gaussianOccupation_radial_factor_le (m N : ℕ) (h : Fin d → ℕ)
    (hh : h ∈ finiteModeHardOccupations d N) :
    (∏ l ∈ Finset.range m, (gaussianOccupationMass h+l)) ≤ ((N:ℝ)+d+m)^m := by
  have hm := gaussianOccupationMass_le_of_hard_occupation N h hh
  calc
    _ ≤ ∏ l ∈ Finset.range m, ((N:ℝ)+d+m) := by
      apply Finset.prod_le_prod₀
      · intro l hl
        dsimp [gaussianOccupationMass]
        positivity
      · intro l hl
        have hn : (l:ℝ) ≤ (m:ℝ) := by exact_mod_cast (Finset.mem_range.mp hl).le
        linarith
    _ = _ := by simp

theorem unshiftedLocalizedCoherentSection_radial_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (m N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => (‖coherentClassicalField b (y,z)‖^2)^m *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (‖coherentClassicalField b (y,z)‖^2)^m *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) ≤
        ((α^2)^m)⁻¹ * ((N:ℝ)+d+m)^m * ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 := by
  let v (h : Fin d → ℕ) := (localizedFiniteModeElectronGraph b L G y h).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  have hr := finiteCoherentExpansion_radial_resolution_scaled m α hα (finiteModeHardOccupations d N) v
  have he (z : Fin d → ℂ) : finiteCoherentExpansion (finiteModeHardOccupations d N) v (α • z) =
      unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z := by
    have hmap := map_finiteCoherentExpansion
      (residualElectronComponentCLM (R := complementOccupationFock b) (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (finiteModeHardOccupations d N) (localizedFiniteModeElectronGraph b L G y) (α • z)
    exact hmap.symm.trans (finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hG y z)
  simp_rw [he] at hr
  simp_rw [coherentClassicalField_norm_sq]
  refine ⟨hr.1,hr.2.trans_le ?_⟩
  have hs := finiteLocalizedCoherentGraphSection_component_resolution b L α hα N G y (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  have hp := finiteLocalizedCoherentGraphSection_physical_component_resolution b L α hα N G hG y (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  have hparse := hs.2.symm.trans hp.2
  rw [localizedElectronSobolevGraph_zero] at hparse
  calc
    _ ≤ ((α^2)^m)⁻¹ * ∑ h ∈ finiteModeHardOccupations d N,
        ((N:ℝ)+d+m)^m * ‖v h‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg (sq_nonneg α) m))
      exact Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right
        (gaussianOccupation_radial_factor_le m N h hh) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum,hparse,mul_assoc]

theorem unshiftedLocalizedCoherentSection_joint_radial_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (m N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => (‖coherentClassicalField b p‖^2)^m *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
    (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), (‖coherentClassicalField b p‖^2)^m *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) ≤
      ((α^2)^m)⁻¹ * ((N:ℝ)+d+m)^m * ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  let C : ℝ := (α^2/Real.pi)^d
  let K : ℝ := ((α^2)^m)⁻¹ * ((N:ℝ)+d+m)^m
  let f (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ := (‖coherentClassicalField b p‖^2)^m *
    ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hf (p) : 0 ≤ f p := mul_nonneg (pow_nonneg (sq_nonneg _) m) (sq_nonneg _)
  have hc : Continuous f := (((continuous_coherentClassicalField b).norm.pow 2).pow m).mul
    ((continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).norm.pow 2)
  have hg (y) := unshiftedLocalizedCoherentSection_radial_moment b L α hα m N G hG y
  have hm := electronLocalization_mass_resolution L hL (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have hb : Integrable (fun y : Spatial.EuclideanSpace3 =>
      C⁻¹*(K*‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2)) :=
    (hm.1.const_mul K).const_mul C⁻¹
  have hi_bound (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, ‖f (y,z)‖) ≤
      C⁻¹*(K*‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2) := by
    have he : (∫ z : Fin d → ℂ, ‖f (y,z)‖) = ∫ z : Fin d → ℂ, f (y,z) :=
      integral_congr_ae (Eventually.of_forall (fun z => Real.norm_of_nonneg (hf (y,z))))
    rw [he]
    calc
      _ = C⁻¹*(C*∫ z : Fin d → ℂ, f (y,z)) := by
        rw [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg y).2 (inv_nonneg.mpr hC.le)
  have hi : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => (hg y).1),?_⟩
    apply hb.mono' hc.aestronglyMeasurable.norm.integral_prod_right'
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hi_bound y)
  refine ⟨hi,?_⟩
  have hint := integral_mono hi.integral_prod_left hb (fun y => by
    simpa only [Real.norm_of_nonneg (hf _)] using hi_bound y)
  have hh := mul_le_mul_of_nonneg_left hint hC.le
  change C*(∫ p, f p ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) ≤ K*_
  rw [integral_prod _ hi]
  simpa only [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul,hm.2] using hh

private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

/-- All moments required by the energy budget, for the actual field law. -/
theorem localizedCoherentFieldLaw_radial_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (m N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1) :
    Integrable (fun f : Spatial.OnePhonon => (‖f‖^2)^m)
      (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ∧
    (∫ f : Spatial.OnePhonon, (‖f‖^2)^m
      ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ≤
      ((α^2)⁻¹*((N:ℝ)+d+m))^m := by
  have hF : Measurable (fun f : Spatial.OnePhonon => (‖f‖^2)^m) :=
    ((continuous_norm.pow 2).pow m).measurable
  have hr := unshiftedLocalizedCoherentSection_joint_radial_moment b L α hL hα m N G hG
  refine ⟨(localizedCoherentFieldLaw_integrable_iff b L α hα N G hG _ hF).mpr hr.1,?_⟩
  rw [localizedCoherentFieldLaw_integral b L α N G hG _ hF]
  rw [hunit,mul_one] at hr
  simpa only [mul_pow,inv_pow] using hr.2

/-- Literal moment bound under the original hard number threshold. -/
theorem localizedCoherentFieldLaw_moment_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C0 : ℝ) (hL : 0 < L) (hα : 0 < α) (m N : ℕ)
    (hN : (N:ℝ) ≤ C0*α^2) (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1) :
    Integrable (fun f : Spatial.OnePhonon => ‖f‖^(2*m))
      (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ∧
    (∫ f : Spatial.OnePhonon, ‖f‖^(2*m)
      ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ≤
      (C0+((d:ℝ)+m)*(α^2)⁻¹)^m := by
  have hr := localizedCoherentFieldLaw_radial_moment b L α hL hα m N G hG hunit
  have hm := mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr (sq_nonneg α))
  have he : (α^2)⁻¹*(C0*α^2) = C0 := by
    calc
      _ = C0*((α^2)⁻¹*α^2) := by ring
      _ = C0 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hα.ne'),mul_one]
  rw [he] at hm
  have hu : (α^2)⁻¹*((N:ℝ)+d+m) ≤ C0+((d:ℝ)+m)*(α^2)⁻¹ := by nlinarith
  refine ⟨by simpa only [pow_mul] using hr.1,?_⟩
  have hb := hr.2.trans (pow_le_pow_left₀ (by positivity) hu m)
  simpa only [pow_mul] using hb

end Spatial.Analysis

end
end

section

/-! Literal bounded-kernel integrability for the same original coherent law,
using its already verified joint radial moments. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J : Type*} {d k : ℕ}

/-- Arbitrary literal bounded Borel kernels, without a normalized-state
hypothesis or a change to the previously constructed probability law. -/
theorem localizedCoherentFieldLaw_kernel_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable (fieldDensityPolynomial F)
      (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) := by
  have hj := (unshiftedLocalizedCoherentSection_joint_radial_moment b L α hL hα k N G hG).1
  have hmeas : Measurable (fun f : Spatial.OnePhonon => (‖f‖^2)^k) :=
    ((continuous_norm.pow 2).pow k).measurable
  have hm := (localizedCoherentFieldLaw_integrable_iff b L α hα N G hG _ hmeas).mpr hj
  have hi : Integrable (fun f : Spatial.OnePhonon => ‖f‖^(2*k))
      (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) := by
    simpa only [pow_mul] using hm
  apply (hi.const_mul A).mono' (continuous_fieldDensityPolynomial F hF hbound).aestronglyMeasurable
  exact Eventually.of_forall (fun f => by
    simpa only [Real.norm_eq_abs] using fieldDensityPolynomial_abs_le F hF hA hbound f)

/-- Joint absolute integrability on the original localization/coherent
parameter space, derived from the same-law integrability above. -/
theorem unshiftedLocalizedCoherentSection_joint_kernel_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      fieldDensityPolynomial F (coherentClassicalField b p) *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  exact (localizedCoherentFieldLaw_integrable_iff b L α hα N G hG _
    (measurable_fieldDensityPolynomial F hF hbound)).mp
      (localizedCoherentFieldLaw_kernel_integrable b L α hL hα N F hF A hA hbound G hG)

end Spatial.Analysis

end
end

section

/-! Exact electron/coherent integral interchange by finite original coherent
coefficients, before integrating the localized observable ordering error. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Finite weighted coherent Gram formula for arbitrary residual Hilbert
vectors; no orthogonality assumption on those vectors. -/
theorem finiteCoherentExpansion_weighted_gram {d : ℕ} (α : ℝ)
    (S : Finset (Fin d → ℕ)) (w : (Fin d → ℂ) → ℂ) (v : (Fin d → ℕ) → E)
    (hw : ∀ r ∈ S, ∀ s ∈ S, Integrable (fun z : Fin d → ℂ =>
      w z * (starRingEnd ℂ (finiteGaussianOccupationAmplitude r (α • z)) *
        finiteGaussianOccupationAmplitude s (α • z)))) :
    Integrable (fun z : Fin d → ℂ => w z * (‖finiteCoherentExpansion S v (α • z)‖^2:ℂ)) ∧
    (∫ z : Fin d → ℂ, w z * (‖finiteCoherentExpansion S v (α • z)‖^2:ℂ)) =
      ∑ r ∈ S, ∑ s ∈ S,
        (∫ z : Fin d → ℂ, w z * (starRingEnd ℂ (finiteGaussianOccupationAmplitude r (α • z)) *
          finiteGaussianOccupationAmplitude s (α • z))) * ⟪v r,v s⟫_ℂ := by
  let H (r s : Fin d → ℕ) (z : Fin d → ℂ) :=
    w z * (starRingEnd ℂ (finiteGaussianOccupationAmplitude r (α • z)) *
      finiteGaussianOccupationAmplitude s (α • z)) * ⟪v r,v s⟫_ℂ
  have hi (r) (hr : r ∈ S) (s) (hs : s ∈ S) : Integrable (H r s) :=
    (hw r hr s hs).mul_const _
  have he (z : Fin d → ℂ) : w z * (‖finiteCoherentExpansion S v (α • z)‖^2:ℂ) =
      ∑ r ∈ S, ∑ s ∈ S, H r s z := by
    rw [show (‖finiteCoherentExpansion S v (α • z)‖^2:ℂ) =
      ⟪finiteCoherentExpansion S v (α • z),finiteCoherentExpansion S v (α • z)⟫_ℂ from
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (finiteCoherentExpansion S v (α • z))).symm]
    unfold finiteCoherentExpansion
    simp_rw [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    dsimp only [H]
    ring
  have hsum := integrable_finsetSum S (fun r hr => integrable_finsetSum S (fun s hs => hi r hr s hs))
  refine ⟨hsum.congr (Eventually.of_forall (fun z => (he z).symm)),?_⟩
  simp_rw [he]
  rw [integral_finsetSum _ (fun r hr => integrable_finsetSum S (fun s hs => hi r hr s hs))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_finsetSum _ (fun s hs => hi r hr s hs)]
  apply Finset.sum_congr rfl
  intro s hs
  exact integral_mul_const _ _

/-- Exact iterated integral on original electron L² classes, obtained from
finite coefficient pairings. Every integrability premise is a scalar Gaussian
coefficient premise, to be discharged for the actual kernel polynomial. -/
theorem finiteCoherentExpansion_L2_weighted_interchange {X : Type*} [MeasurableSpace X]
    [CompleteSpace E] (μ : Measure X) {d : ℕ} (α : ℝ)
    (S : Finset (Fin d → ℕ)) (w : (Fin d → ℂ) → ℂ)
    (v : (Fin d → ℕ) → Lp E 2 μ)
    (hw : ∀ r ∈ S, ∀ s ∈ S, Integrable (fun z : Fin d → ℂ =>
      w z * (starRingEnd ℂ (finiteGaussianOccupationAmplitude r (α • z)) *
        finiteGaussianOccupationAmplitude s (α • z)))) :
    Integrable (fun x => ∫ z : Fin d → ℂ,
      w z * (‖finiteCoherentExpansion S (fun h => v h x) (α • z)‖^2:ℂ)) μ ∧
    (∫ z : Fin d → ℂ, w z * (‖finiteCoherentExpansion S v (α • z)‖^2:ℂ)) =
      ∫ x, (∫ z : Fin d → ℂ,
        w z * (‖finiteCoherentExpansion S (fun h => v h x) (α • z)‖^2:ℂ)) ∂μ := by
  let C (r s : Fin d → ℕ) := ∫ z : Fin d → ℂ,
    w z * (starRingEnd ℂ (finiteGaussianOccupationAmplitude r (α • z)) *
      finiteGaussianOccupationAmplitude s (α • z))
  let H (x : X) := ∑ r ∈ S, ∑ s ∈ S, C r s * ⟪v r x,v s x⟫_ℂ
  have hi (r s : Fin d → ℕ) : Integrable (fun x => C r s * ⟪v r x,v s x⟫_ℂ) μ :=
    (L2.integrable_inner (𝕜 := ℂ) (v r) (v s)).const_mul _
  have hH : Integrable H μ := integrable_finsetSum S
    (fun r hr => integrable_finsetSum S (fun s hs => hi r s))
  have he (x : X) : (∫ z : Fin d → ℂ,
      w z * (‖finiteCoherentExpansion S (fun h => v h x) (α • z)‖^2:ℂ)) = H x :=
    (finiteCoherentExpansion_weighted_gram α S w (fun h => v h x) hw).2
  refine ⟨hH.congr (Eventually.of_forall (fun x => (he x).symm)),?_⟩
  rw [(finiteCoherentExpansion_weighted_gram α S w v hw).2]
  calc
    _ = ∫ x, H x ∂μ := by
      dsimp only [H]
      rw [integral_finsetSum _ (fun r hr => integrable_finsetSum S (fun s hs => hi r s))]
      apply Finset.sum_congr rfl
      intro r hr
      rw [integral_finsetSum _ (fun s hs => hi r s)]
      apply Finset.sum_congr rfl
      intro s hs
      rw [integral_const_mul,L2.inner_def]
    _ = _ := integral_congr_ae (Eventually.of_forall (fun x => (he x).symm))

/-- The Gaussian coefficient premises above hold for the actual physical
kernel polynomial, in every pair of finite occupation indices. -/
theorem physicalKernel_coherent_gram_integrable {J : Type*} {d k : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (α : ℝ) (hα : 0 < α)
    (F : Spatial.Bosons.Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A) (r s : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (starRingEnd ℂ (finiteGaussianOccupationAmplitude r (α • z)) *
          finiteGaussianOccupationAmplitude s (α • z))) := by
  have hr (p : Fin d → ℕ) : Integrable (fun z : Fin d → ℂ =>
      (∑ j, ‖z j‖^2)^k * ‖finiteGaussianOccupationAmplitude p (α • z)‖^2) := by
    have hi := finiteCoherentExpansion_scaled_radial_integrable k α hα {p}
      (fun _ : Fin d → ℕ => (1:ℂ))
    simpa only [finiteCoherentExpansion,Finset.sum_singleton,smul_eq_mul,mul_one] using hi
  have hP : Continuous (fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_fieldDensityPolynomial F hF hbound).comp
      ((continuous_coherentClassicalField b).comp (continuous_const.prodMk continuous_id)))
  have ha (p : Fin d → ℕ) : Continuous (fun z : Fin d → ℂ => finiteGaussianOccupationAmplitude p (α • z)) :=
    (continuous_finiteGaussianOccupationAmplitude p).comp (continuous_const_smul α)
  have hc := hP.mul ((Complex.continuous_conj.comp (ha r)).mul (ha s))
  apply (((hr r).add (hr s)).const_mul A).mono' hc.aestronglyMeasurable
  refine Eventually.of_forall (fun z => ?_)
  have hp := fieldDensityPolynomial_abs_le F hF hA hbound (coherentClassicalField b (y,z))
  rw [pow_mul,coherentClassicalField_norm_sq] at hp
  have hab : ‖finiteGaussianOccupationAmplitude r (α • z)‖ *
      ‖finiteGaussianOccupationAmplitude s (α • z)‖ ≤
      ‖finiteGaussianOccupationAmplitude r (α • z)‖^2 +
        ‖finiteGaussianOccupationAmplitude s (α • z)‖^2 := by
    nlinarith [sq_nonneg (‖finiteGaussianOccupationAmplitude r (α • z)‖ -
      ‖finiteGaussianOccupationAmplitude s (α • z)‖)]
  change ‖(fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
    (starRingEnd ℂ (finiteGaussianOccupationAmplitude r (α • z)) *
      finiteGaussianOccupationAmplitude s (α • z))‖ ≤
    A*((∑ j, ‖z j‖^2)^k * ‖finiteGaussianOccupationAmplitude r (α • z)‖^2 +
      (∑ j, ‖z j‖^2)^k * ‖finiteGaussianOccupationAmplitude s (α • z)‖^2)
  simp only [norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (A*(∑ j, ‖z j‖^2)^k) *
        (‖finiteGaussianOccupationAmplitude r (α • z)‖ * ‖finiteGaussianOccupationAmplitude s (α • z)‖) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (A*(∑ j, ‖z j‖^2)^k) *
        (‖finiteGaussianOccupationAmplitude r (α • z)‖^2 + ‖finiteGaussianOccupationAmplitude s (α • z)‖^2) :=
      mul_le_mul_of_nonneg_left hab (mul_nonneg hA (by positivity))
    _ = _ := by ring

/-- The exact physical-kernel coherent integral commutes with the original
electron L² integral, for every original hard-cutoff state. -/
theorem finiteModeCoherentEvaluation_electron_kernel_interchange {J : Type*} {d k : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ Spatial.Bosons.OneBoson)
    (y : Spatial.EuclideanSpace3) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (F : Spatial.Bosons.Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (Y : ElectronPhononSpace)
    (hY : (Spatial.Bosons.cutoff Spatial.Bosons.Sector N).compLpL 2 volume Y = Y) :
    let w := fun z : Fin d → ℂ => (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ)
    Integrable (fun x : Spatial.EuclideanSpace3 => ∫ z : Fin d → ℂ,
      w z * (‖Spatial.Bosons.finiteModeCoherentEvaluation b α (Y x) z‖^2:ℂ)) ∧
    (∫ z : Fin d → ℂ, w z * (‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2:ℂ)) =
      ∫ x : Spatial.EuclideanSpace3, ∫ z : Fin d → ℂ,
        w z * (‖Spatial.Bosons.finiteModeCoherentEvaluation b α (Y x) z‖^2:ℂ) := by
  let v (p : Fin d → ℕ) := (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y
  let w := fun z : Fin d → ℂ => (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ)
  have hi := finiteCoherentExpansion_L2_weighted_interchange volume α
    (finiteModeHardOccupations d N) w v (fun r hr s hs =>
      physicalKernel_coherent_gram_integrable b y α hα F hF A hA hbound r s)
  have hcut := (Spatial.Bosons.cutoff Spatial.Bosons.Sector N).coeFn_compLpL Y
  rw [hY] at hcut
  have hc : ∀ᵐ x ∂volume, ∀ p : Fin d → ℕ,
      v p x = Spatial.Bosons.finiteModeFockFactorization b (Y x) p :=
    ae_all_iff.mpr (fun p => (finiteModeElectronCoefficientCLM b p).coeFn_compLpL Y)
  have he : (fun x : Spatial.EuclideanSpace3 => ∫ z : Fin d → ℂ,
      w z * (‖finiteCoherentExpansion (finiteModeHardOccupations d N) (fun p => v p x) (α • z)‖^2:ℂ)) =ᵐ[volume]
      (fun x => ∫ z : Fin d → ℂ, w z * (‖Spatial.Bosons.finiteModeCoherentEvaluation b α (Y x) z‖^2:ℂ)) := by
    filter_upwards [hc,hcut] with x hx hxc
    apply integral_congr_ae
    refine Eventually.of_forall (fun z => ?_)
    dsimp only
    rw [finiteModeCoherentEvaluation_eq_finite_of_cutoff b N (Y x) hxc.symm α z]
    simp only [hx]
  refine ⟨hi.1.congr he,?_⟩
  have hleft : (fun z : Fin d → ℂ => w z * (‖finiteCoherentExpansion (finiteModeHardOccupations d N) v (α • z)‖^2:ℂ)) =
      (fun z => w z * (‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2:ℂ)) := by
    funext z
    rw [finiteModeCoherentEvaluation_electron_eq_finite b N α z Y hY]
  rw [←hleft]
  exact hi.2.trans (integral_congr_ae he)

end Spatial.Analysis

end
end
