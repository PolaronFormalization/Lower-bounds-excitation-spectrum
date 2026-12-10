import ExcitationLowerBound.Coherent.Measure.CoherentLawExpectations
import ExcitationLowerBound.Coherent.Measure.PekarResidualVariational
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.FieldEnergy
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Classical.Stability.Field
import StrongCoupling.Classical.Stability.Global
import StrongCoupling.Spatial.Basic

/-!
# Coherent Field Energy Stability
-/

section

/-! The finite coherent radial moment needed for the field second moment and
Pekar-energy integrability, with the exact alpha scaling. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The finite first radial moment; no orthogonality of residual coefficients is required. -/
theorem finiteCoherentExpansion_first_radial_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2) =
        (α^2)⁻¹ * ∑ h ∈ F, gaussianOccupationMass h * ‖v h‖^2 := by
  let f (w : Fin d → ℂ) : ℝ := (∑ j, ‖w j‖^2)*‖finiteCoherentExpansion F v w‖^2
  let g (z : Fin d → ℂ) : ℝ := (∑ j, ‖z j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2
  have hA : α^2 ≠ 0 := pow_ne_zero 2 hα.ne'
  have hb : Integrable f volume ∧ (∫ w : Fin d → ℂ, f w) =
      Real.pi^d * ∑ h ∈ F, gaussianOccupationMass h * ‖v h‖^2 := by
    simpa only [pow_one,Finset.prod_range_succ,Finset.prod_range_zero,zero_add,
      mul_one,one_mul,Nat.cast_zero,add_zero] using finiteCoherentExpansion_radial_moments 1 F v
  have hs (z : Fin d → ℂ) : (∑ j, ‖(α • z) j‖^2) = α^2 * (∑ j, ‖z j‖^2) := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [Finset.mul_sum]
  have he (z : Fin d → ℂ) : f (α • z) = α^2 * g z := by
    change (∑ j, ‖(α • z) j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2 =
      α^2*((∑ j, ‖z j‖^2)*‖finiteCoherentExpansion F v (α • z)‖^2)
    rw [hs,mul_assoc]
  have hi := (integrable_comp_smul_iff volume f hα.ne').mpr hb.1
  have hg : Integrable g volume := by
    have hh := hi.const_mul (α^2)⁻¹
    convert hh using 1
    funext z
    rw [he,← mul_assoc,inv_mul_cancel₀ hA,one_mul]
  refine ⟨hg,?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,smul_eq_mul] at hdil
  have hres : (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, f (α • z)) =
      ∑ h ∈ F, gaussianOccupationMass h * ‖v h‖^2 := by
    rw [hdil,hb.2,div_pow,pow_mul]
    have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
    have ha : (α^2)^d ≠ 0 := pow_ne_zero d hA
    field_simp
  simp_rw [he] at hres
  rw [integral_const_mul] at hres
  calc
    _ = (α^2)⁻¹ * ((α^2/Real.pi)^d * (α^2 * ∫ z : Fin d → ℂ, g z)) := by
      field_simp
      ring
    _ = _ := by rw [hres]

theorem finiteCoherentExpansion_operator_first_radial_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) (A : E →L[ℂ] S) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2)*‖A (finiteCoherentExpansion F v (α • z))‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2)*‖A (finiteCoherentExpansion F v (α • z))‖^2) =
        (α^2)⁻¹ * ∑ h ∈ F, gaussianOccupationMass h * ‖A (v h)‖^2 := by
  simp_rw [map_finiteCoherentExpansion]
  exact finiteCoherentExpansion_first_radial_resolution_scaled α hα F (fun h => A (v h))

open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The literal occupation mass in the finite Gaussian formula is at most N+d. -/
theorem gaussianOccupationMass_le_of_hard_occupation (N : ℕ) (h : Fin d → ℕ)
    (hh : h ∈ finiteModeHardOccupations d N) : gaussianOccupationMass h ≤ (N:ℝ)+d := by
  have hn := (mem_finiteModeHardOccupations N h).mp hh
  have he : gaussianOccupationMass h = (∑ j : Fin d, (h j:ℝ)) + (d:ℝ) := by
    simp [gaussianOccupationMass,Finset.sum_add_distrib]
  have hc : (∑ j : Fin d, (h j:ℝ)) ≤ (N:ℝ) := by exact_mod_cast hn
  rw [he]
  linarith

end Spatial.Analysis

end
end

section

/-! The actual physical field second moment, with the original hard cutoff
and localization, as required for the projected energy integrability. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem unshiftedLocalizedCoherentSection_field_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => ‖coherentClassicalField b (y,z)‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖coherentClassicalField b (y,z)‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) ≤
        (α^2)⁻¹ * ((N:ℝ)+d) * ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 := by
  have hr := finiteCoherentExpansion_operator_first_radial_resolution_scaled α hα
    (finiteModeHardOccupations d N) (localizedFiniteModeElectronGraph b L G y)
    (residualElectronComponentCLM (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  change Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2) *
      ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2) *
      ‖(finiteLocalizedCoherentGraphSection b L α N G (y,z)).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2) =
      (α^2)⁻¹ * ∑ h ∈ finiteModeHardOccupations d N, gaussianOccupationMass h *
        ‖(localizedFiniteModeElectronGraph b L G y h).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 at hr
  simp_rw [finiteLocalizedCoherentGraphSection_zero_eq_original b L α N G hG y] at hr
  simp_rw [coherentClassicalField_norm_sq]
  refine ⟨hr.1,hr.2.trans_le ?_⟩
  have hs := finiteLocalizedCoherentGraphSection_component_resolution b L α hα N G y (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  have hp := finiteLocalizedCoherentGraphSection_physical_component_resolution b L α hα N G hG y (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  have he := hs.2.symm.trans hp.2
  rw [localizedElectronSobolevGraph_zero] at he
  calc
    _ ≤ (α^2)⁻¹ * ∑ h ∈ finiteModeHardOccupations d N, ((N:ℝ)+d) *
        ‖(localizedFiniteModeElectronGraph b L G y h).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg α))
      exact Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right
        (gaussianOccupationMass_le_of_hard_occupation N h hh) (sq_nonneg _))
    _ = _ := by rw [← Finset.mul_sum,he,mul_assoc]

/-- The physical field second moment is finite jointly in both parameters.
The bound is uniform in the localization scale and uses the original mass. -/
theorem unshiftedLocalizedCoherentSection_joint_field_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      ‖coherentClassicalField b p‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
    (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
      ‖coherentClassicalField b p‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) ≤
      (α^2)⁻¹ * ((N:ℝ)+d) * ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  let C : ℝ := (α^2/Real.pi)^d
  let K : ℝ := (α^2)⁻¹ * ((N:ℝ)+d)
  let f (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ :=
    ‖coherentClassicalField b p‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hf (p) : 0 ≤ f p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc : Continuous f := ((continuous_coherentClassicalField b).norm.pow 2).mul
    ((continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).norm.pow 2)
  have hg (y) := unshiftedLocalizedCoherentSection_field_moment b L α hα N G hG y
  have hm := electronLocalization_mass_resolution L hL (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have hb : Integrable (fun y : Spatial.EuclideanSpace3 =>
      C⁻¹ * (K * ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2)) :=
    (hm.1.const_mul K).const_mul C⁻¹
  have hi_bound (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, ‖f (y,z)‖) ≤
      C⁻¹ * (K * ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2) := by
    have he : (∫ z : Fin d → ℂ, ‖f (y,z)‖) = ∫ z : Fin d → ℂ, f (y,z) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => Real.norm_of_nonneg (hf (y,z)))
    rw [he]
    calc
      _ = C⁻¹ * (C * ∫ z : Fin d → ℂ, f (y,z)) := by
        rw [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg y).2 (inv_nonneg.mpr hC.le)
  have hi : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => (hg y).1),?_⟩
    apply hb.mono' (hc.aestronglyMeasurable.norm.integral_prod_right')
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg _))]
      exact hi_bound y)
  refine ⟨hi,?_⟩
  have hint : Integrable (fun y : Spatial.EuclideanSpace3 => ∫ z : Fin d → ℂ, f (y,z)) :=
    hi.integral_prod_left
  have heint := integral_mono hint hb (fun y => by
    simpa only [Real.norm_of_nonneg (hf _)] using hi_bound y)
  have hh := mul_le_mul_of_nonneg_left heint hC.le
  change C * (∫ p, f p ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) ≤ K * _
  rw [integral_prod _ hi]
  simpa only [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul,hm.2] using hh

end Spatial.Analysis

end
end

section

/-! Integrability of the literal normalized-electron field infimum against the
actual coherent norm density; no assumed energy-integrability premise. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J : Type*} {d : ℕ}

/-- The field energy is controlled by a constant and the physical
field second moment, using its already verified exact variational envelope. -/
theorem norm_pekarJointEnergy_infimum_le (η : Spatial.OnePhonon) :
    ‖sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' pekarNormalizedSet)‖ ≤
      |StrongCoupling.Pekar.massEnergy 1| + 2*‖η‖^2 + 2*‖StrongCoupling.Pekar.centeredField‖^2 := by
  have he := StrongCoupling.Pekar.jointEnergy_infimum_envelope η
  have hl : StrongCoupling.Pekar.massEnergy 1 ≤ sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' pekarNormalizedSet) := he.1
  have hu : sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' pekarNormalizedSet) ≤
      StrongCoupling.Pekar.massEnergy 1+‖η-StrongCoupling.Pekar.centeredField‖^2 := he.2
  have ht := norm_sub_le η StrongCoupling.Pekar.centeredField
  have hs : ‖η-StrongCoupling.Pekar.centeredField‖^2 ≤ 2*‖η‖^2+2*‖StrongCoupling.Pekar.centeredField‖^2 := by
    nlinarith [norm_nonneg (η-StrongCoupling.Pekar.centeredField),norm_nonneg η,norm_nonneg StrongCoupling.Pekar.centeredField,
      sq_nonneg (‖η‖-‖StrongCoupling.Pekar.centeredField‖)]
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have h := neg_abs_le (StrongCoupling.Pekar.massEnergy 1)
    linarith [sq_nonneg ‖η‖,sq_nonneg ‖StrongCoupling.Pekar.centeredField‖]
  · linarith [le_abs_self (StrongCoupling.Pekar.massEnergy 1)]

theorem unshiftedLocalizedCoherentSection_pekarEnergy_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u (coherentClassicalField b p)) '' pekarNormalizedSet) *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let m (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ :=
    ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
  let E (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ :=
    sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u (coherentClassicalField b p)) '' pekarNormalizedSet)
  let K : ℝ := |StrongCoupling.Pekar.massEnergy 1|+2*‖StrongCoupling.Pekar.centeredField‖^2
  have hm := (unshiftedLocalizedCoherentSection_joint_mass_resolution b L α hL hα N G hG).1
  have hf := (unshiftedLocalizedCoherentSection_joint_field_moment b L α hL hα N G hG).1
  have hb : Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      K*m p+2*(‖coherentClassicalField b p‖^2*m p))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    (hm.const_mul K).add (hf.const_mul 2)
  have hc : Continuous m := (continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).norm.pow 2
  have he : Measurable E := measurable_pekarJointEnergy_infimum.comp
    (continuous_coherentClassicalField b).measurable
  apply hb.mono' (he.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact Eventually.of_forall (fun p => by
    change ‖E p*m p‖ ≤ K*m p+2*(‖coherentClassicalField b p‖^2*m p)
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ m p from sq_nonneg _)]
    have h := mul_le_mul_of_nonneg_right (norm_pekarJointEnergy_infimum_le (coherentClassicalField b p))
      (show 0 ≤ m p from sq_nonneg _)
    change ‖E p‖*m p ≤ K*m p+2*(‖coherentClassicalField b p‖^2*m p)
    dsimp only [E] at h ⊢
    dsimp only [K]
    nlinarith)

end Spatial.Analysis

end
end

section

/-! Actual-law energy integrability and orbital stability needed in the
retained omitted-mode budget. All analytic inputs are already verified. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J : Type*} {d : ℕ}

private theorem measurable_physicalFieldEnergy : Measurable StrongCoupling.Pekar.fieldEnergy :=
  measurable_pekarJointEnergy_infimum

theorem localizedCoherentFieldLaw_pekarEnergy_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    Integrable StrongCoupling.Pekar.fieldEnergy (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) :=
  (localizedCoherentFieldLaw_integrable_iff b L α hα N G hG StrongCoupling.Pekar.fieldEnergy measurable_physicalFieldEnergy).mpr
    (unshiftedLocalizedCoherentSection_pekarEnergy_integrable b L α hL hα N G hG)

theorem localizedCoherentFieldLaw_pekarEnergy_expectation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    (∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f
      ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) =
      (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ),
        StrongCoupling.Pekar.fieldEnergy (coherentClassicalField b p) *
          ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
            ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) :=
  localizedCoherentFieldLaw_integral b L α N G hG StrongCoupling.Pekar.fieldEnergy measurable_physicalFieldEnergy

/-- Stability is applied to the actual pushforward probability law. The
orbital distance integral is proved finite from energy integrability. -/
theorem localizedCoherentFieldLaw_orbital_stability
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1) :
    Integrable (fun f : Spatial.OnePhonon => (StrongCoupling.Pekar.fieldOrbitDistance f)^2)
      (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ∧
    StrongCoupling.Pekar.fieldStabilityConstant * (∫ f : Spatial.OnePhonon, (StrongCoupling.Pekar.fieldOrbitDistance f)^2
      ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ≤
      ∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1
        ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
  let law := localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  let : IsProbabilityMeasure law := localizedCoherentFieldLaw_isProbability b L α hL hα N G hG hunit
  have hE := localizedCoherentFieldLaw_pekarEnergy_integrable b L α hL hα N G hG
  have hEx : Integrable (fun f : Spatial.OnePhonon => StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1) law :=
    hE.sub (integrable_const _)
  have hτ := StrongCoupling.Pekar.global_field_stability.1
  have hs := StrongCoupling.Pekar.global_field_stability.2
  have hd : Continuous StrongCoupling.Pekar.fieldOrbitDistance := Metric.continuous_infDist_pt _
  have hb (f : Spatial.OnePhonon) : (StrongCoupling.Pekar.fieldOrbitDistance f)^2 ≤
      StrongCoupling.Pekar.fieldStabilityConstant⁻¹*(StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1) := by
    calc
      _ = StrongCoupling.Pekar.fieldStabilityConstant⁻¹*(StrongCoupling.Pekar.fieldStabilityConstant*(StrongCoupling.Pekar.fieldOrbitDistance f)^2) := by
        rw [← mul_assoc,inv_mul_cancel₀ hτ.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs f) (inv_nonneg.mpr hτ.le)
  have hi : Integrable (fun f : Spatial.OnePhonon => (StrongCoupling.Pekar.fieldOrbitDistance f)^2) law := by
    apply (hEx.const_mul StrongCoupling.Pekar.fieldStabilityConstant⁻¹).mono' (hd.pow 2).aestronglyMeasurable
    exact Eventually.of_forall (fun f => by
      change ‖(StrongCoupling.Pekar.fieldOrbitDistance f)^2‖ ≤
        StrongCoupling.Pekar.fieldStabilityConstant⁻¹*(StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hb f)
  refine ⟨hi,?_⟩
  have hh := integral_mono (hi.const_mul StrongCoupling.Pekar.fieldStabilityConstant) hEx hs
  rwa [integral_const_mul] at hh

end Spatial.Analysis

end
end
