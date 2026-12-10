import ExcitationLowerBound.Electron.Localization.PhysicalEnergySublevels
import ExcitationLowerBound.Ground.Preparation.PekarBandApproximation
import ExcitationLowerBound.Ground.Preparation.PekarProductFormDomain
import ExcitationLowerBound.Tube.Gap.FiberExteriorGap
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Inverse Fourth Threshold
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original singular annihilation form evaluated on the actual coherent product. -/
def pekarCoherentSingularValue (α : ℝ) (hα : 1 ≤ α) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (η : Spatial.OnePhonon) : ℂ :=
  weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    α hα (dilationAmplitude (2*Real.pi))
    (alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η))
    (alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η))

theorem continuous_pekarCoherentSingularValue (α : ℝ) (hα : 1 ≤ α) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    Continuous (pekarCoherentSingularValue α hα ψ) := by
  let B := weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    α hα (dilationAmplitude (2*Real.pi))
  have hu := (alphaFullFormGraphMap α (by linarith)).continuous.comp
    (continuous_pekarCoherentProductFormInput α ψ)
  exact (B.continuous.comp hu).clm_apply hu

theorem pekarCoherentSingularValue_eq (α : ℝ) (hα : 1 ≤ α) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (η : Spatial.OnePhonon) : pekarCoherentSingularValue α hα ψ η=⟪StrongCoupling.Pekar.optimalField ψ,η⟫_ℂ := by
  let ηn : ℕ → Spatial.OnePhonon := fun n => physicalFourierUnitary.symm
    (weakCutoffL2 (weakCutoffStep n) (physicalFourierUnitary η))
  have hn : Tendsto ηn atTop (𝓝 η) := by
    have h := (physicalFourierUnitary (H := ℂ)).symm.continuous.tendsto
      (physicalFourierUnitary η)
    have ht := h.comp (weakCutoffL2_tendsto (physicalFourierUnitary η))
    rw [LinearIsometryEquiv.symm_apply_apply] at ht
    convert ht using 1
    rfl
  have he (n : ℕ) : pekarCoherentSingularValue α hα ψ (ηn n)=⟪StrongCoupling.Pekar.optimalField ψ,ηn n⟫_ℂ := by
    obtain ⟨L,hL,hband⟩ := weakCutoffL2_eventually_inverseNorm
      (weakCutoffStep n) (weakCutoffStep_pos n) (physicalFourierUnitary η)
    apply pekarCoherentProductFormInput_band_singular α hα ψ (ηn n) L hL
    intro Λ hΛ
    simpa only [ηn,LinearIsometryEquiv.apply_symm_apply] using hband Λ hΛ
  have hl := ((continuous_pekarCoherentSingularValue α hα ψ).tendsto η).comp hn
  have hr := (continuous_const.inner continuous_id :
    Continuous (fun ξ : Spatial.OnePhonon => ⟪StrongCoupling.Pekar.optimalField ψ,ξ⟫_ℂ)).tendsto η |>.comp hn
  exact tendsto_nhds_unique hl (hr.congr' (Filter.EventuallyEq.symm (Eventually.of_forall he)))

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem pekarCoherentProductFormInput_graph_norm_sq (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) :
    ‖pekarCoherentProductFormInput α ψ η‖^2=
      ‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2+
        α^2*‖η‖^2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  change ‖pekarProductFormInput ψ (pekarCoherentNumberInput ((α:ℂ) • η))‖^2=_
  rw [pekarProductFormInput_graph_norm_sq,pekarCoherentNumberInput_norm,
    pekarCoherentNumberInput_half_energy,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,one_pow,one_mul]

theorem pekarCoherentProductFormInput_energy (α : ℝ) (hα : 1 ≤ α) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hψ : ‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2=1) (η : OneBoson) :
    (fullSpacePhysicalForm α hα
      (show freeFormOperator.domain from pekarCoherentProductFormInput α ψ η)
      (show freeFormOperator.domain from pekarCoherentProductFormInput α ψ η)).re=
      StrongCoupling.Pekar.jointEnergy ψ η := by
  have hq := fullSpacePhysicalForm_diagonal_graph α hα (pekarCoherentProductFormInput α ψ η)
  have hs := pekarCoherentSingularValue_eq α hα ψ η
  change weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    α hα (dilationAmplitude (2*Real.pi))
    (alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η))
    (alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η))=_ at hs
  rw [pekarCoherentProductFormInput_graph_norm_sq,pekarCoherentProductFormInput_norm_sq,
    pekarCoherentProductFormInput_number_norm_sq,hs,hψ] at hq
  have hi : (⟪StrongCoupling.Pekar.optimalField ψ,η⟫_ℂ).re=(⟪η,StrongCoupling.Pekar.optimalField ψ⟫_ℂ).re := by
    have h := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) η (StrongCoupling.Pekar.optimalField ψ))
    simpa only [Complex.star_def,Complex.conj_re] using h
  rw [hi] at hq
  have hf := pekarCoherentProductFormInput_free_energy α (by linarith) ψ η
  rw [pekarCoherentProductFormInput_momentum_norm_sq,
    pekarCoherentProductFormInput_number_norm_sq,hψ,mul_one] at hf
  rw [StrongCoupling.Pekar.jointEnergy_eq]
  nlinarith only [hq,hf]

theorem pekarCoherentTrial_energy (α : ℝ) (hα : 1 ≤ α) :
    (fullSpacePhysicalForm α hα
      (show freeFormOperator.domain from pekarCoherentProductFormInput α StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredField)
      (show freeFormOperator.domain from pekarCoherentProductFormInput α StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredField)).re=StrongCoupling.Pekar.massEnergy 1 := by
  rw [pekarCoherentProductFormInput_energy α hα StrongCoupling.Pekar.centeredMinimizer
    StrongCoupling.Pekar.centeredMinimizer_mass,StrongCoupling.Pekar.centeredField_jointEnergy]

end Spatial.Analysis

end
end

section

noncomputable section
open Set
namespace Spatial.Analysis
open Spatial.Bosons

/-- The exact original full-space unit-vector energy set; normalization uses the ambient norm. -/
def fullSpacePhysicalUnitEnergies (α : ℝ) (hα : 1 ≤ α) : Set ℝ :=
  (fun u : FreeFormDomain => (fullSpacePhysicalForm α hα
    (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re) ''
      {u : FreeFormDomain | ‖u.val‖=1}

def fullSpacePhysicalBottom (α : ℝ) (hα : 1 ≤ α) : ℝ :=
  sInf (fullSpacePhysicalUnitEnergies α hα)

theorem pekarCoherentTrial_norm (α : ℝ) :
    ‖(pekarCoherentProductFormInput α StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredField).val‖=1 := by
  have h := pekarCoherentProductFormInput_norm_sq α StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredField
  rw [StrongCoupling.Pekar.centeredMinimizer_mass] at h
  nlinarith [norm_nonneg (pekarCoherentProductFormInput α StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredField).val]

theorem fullSpacePhysicalUnitEnergies_nonempty (α : ℝ) (hα : 1 ≤ α) :
    (fullSpacePhysicalUnitEnergies α hα).Nonempty :=
  ⟨StrongCoupling.Pekar.massEnergy 1,pekarCoherentProductFormInput α StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredField,
    pekarCoherentTrial_norm α,pekarCoherentTrial_energy α hα⟩

theorem fullSpacePhysicalForm_semibounded (α : ℝ) (hα : 1 ≤ α) :
    ∃ C : ℝ, ∀ u : FreeFormDomain, C*‖u.val‖^2 ≤
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re := by
  let C := -(weightedFullInteractionRemainder unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (-dilationAmplitude (2*Real.pi))+1)
  refine ⟨C,?_⟩
  intro u
  have h := weightedFullAlphaHamiltonianForm_bounded_below unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    α hα (-dilationAmplitude (2*Real.pi))
    (fullPhysicalGraphLift α hα (show freeFormOperator.domain from u))
  rw [fullPhysicalGraphLift_ambient] at h
  exact h

theorem fullSpacePhysicalUnitEnergies_bddBelow (α : ℝ) (hα : 1 ≤ α) :
    BddBelow (fullSpacePhysicalUnitEnergies α hα) := by
  obtain ⟨C,hC⟩ := fullSpacePhysicalForm_semibounded α hα
  refine ⟨C,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have h := hC u
  rw [hu,one_pow,mul_one] at h
  exact h

theorem fullSpacePhysicalBottom_le_ePek (α : ℝ) (hα : 1 ≤ α) :
    fullSpacePhysicalBottom α hα ≤ StrongCoupling.Pekar.massEnergy 1 := by
  apply csInf_le (fullSpacePhysicalUnitEnergies_bddBelow α hα)
  exact ⟨pekarCoherentProductFormInput α StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredField,
    pekarCoherentTrial_norm α,pekarCoherentTrial_energy α hα⟩

theorem fullSpacePhysicalBottom_lower_bound (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain) :
    fullSpacePhysicalBottom α hα*‖u.val‖^2 ≤
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re := by
  by_cases hu : u.val=0
  · have hz : (show freeFormOperator.domain from u)=0 := Subtype.ext hu
    rw [hu,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,hz,map_zero,Complex.zero_re]
  · let v : FreeFormDomain := ((‖u.val‖⁻¹:ℝ):ℂ) • u
    have hv : ‖v.val‖=1 := freeFormDomain_normalized_val_norm u hu
    have he : fullSpacePhysicalBottom α hα ≤
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from v)
          (show freeFormOperator.domain from v)).re :=
      csInf_le (fullSpacePhysicalUnitEnergies_bddBelow α hα) ⟨v,hv,rfl⟩
    rw [fullSpacePhysicalForm_normalization α hα u hu,mul_comm]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg ‖u.val‖)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

theorem fullSpacePhysicalBottom_approximate (α : ℝ) (hα : 1 ≤ α)
    (d : ℝ) (hd : 0 < d) : ∃ u : FreeFormDomain, ‖u.val‖=1 ∧
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ fullSpacePhysicalBottom α hα+d := by
  obtain ⟨e,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_csInf_lt
    (fullSpacePhysicalUnitEnergies_nonempty α hα)
    (show sInf (fullSpacePhysicalUnitEnergies α hα)<fullSpacePhysicalBottom α hα+d by
      change fullSpacePhysicalBottom α hα<fullSpacePhysicalBottom α hα+d
      linarith)
  exact ⟨u,hu,he.le⟩

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem exists_physical_number_exterior_gap :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain),
      (∀ n : ℕ, (n:ℝ) < C₀*α^2 → bochnerCoordinate MeasureTheory.volume Sector n u.val=0) →
      (StrongCoupling.Pekar.massEnergy 1+1)*‖u.val‖^2 ≤
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
          (show freeFormOperator.domain from u)).re := by
  obtain ⟨ι,B,_⟩ := exists_hilbertBasis ℂ OneBoson
  obtain ⟨C,hC,hco⟩ := fullSpacePhysicalForm_uniform_coercivity B
  let C₀ : ℝ := 2*(|StrongCoupling.Pekar.massEnergy 1|+C+2)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀,hC₀,?_⟩
  intro α hα u hs
  have hαpos : 0 < α := by linarith only [hα]
  have hn := physicalNumberHalf_norm_sq_ge_of_exterior (C₀*α^2) (uniformRootInput u) hs
  have hm := mul_le_mul_of_nonneg_left hn (sq_nonneg α⁻¹)
  have hcancel : α⁻¹^2*(C₀*α^2*‖u.val‖^2)=C₀*‖u.val‖^2 := by
    field_simp [ne_of_gt hαpos]
  have hn' : C₀*‖u.val‖^2 ≤ α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by
    change α⁻¹^2*(C₀*α^2*‖u.val‖^2) ≤ α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 at hm
    rw [hcancel] at hm
    exact hm
  have hc := hco α hα u
  have he := mul_le_mul_of_nonneg_right (le_abs_self (StrongCoupling.Pekar.massEnergy 1)) (sq_nonneg ‖u.val‖)
  have hp := sq_nonneg ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖
  dsimp only [C₀] at hn'
  nlinarith only [hc,hn',he,hp]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Uniform crude kinetic/number control of actual approximate bottom vectors,
using only coercivity and the proved trial upper bound. -/
theorem fullSpacePhysicalBottom_approximate_budget :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : ℝ) (hα : 1 ≤ α), ∃ u : FreeFormDomain,
      ‖u.val‖=1 ∧
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ fullSpacePhysicalBottom α hα+α⁻¹^4 ∧
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 ≤ K := by
  obtain ⟨ι,B,_⟩ := exists_hilbertBasis ℂ OneBoson
  obtain ⟨C,hC,hco⟩ := fullSpacePhysicalForm_uniform_coercivity B
  refine ⟨2*(|StrongCoupling.Pekar.massEnergy 1|+C+1),by positivity,?_⟩
  intro α hα
  have hpos : 0 < α := by linarith
  have hdpos : 0 < α⁻¹^4 := pow_pos (inv_pos.mpr hpos) 4
  have hdle : α⁻¹^4 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hpos.le) ((inv_le_one₀ hpos).mpr hα)
  obtain ⟨u,hu,he⟩ := fullSpacePhysicalBottom_approximate α hα (α⁻¹^4) hdpos
  refine ⟨u,hu,he,?_⟩
  have hc := hco α hα u
  rw [hu,one_pow,mul_one] at hc
  have hb := fullSpacePhysicalBottom_le_ePek α hα
  have hp := le_abs_self (StrongCoupling.Pekar.massEnergy 1)
  linarith

end Spatial.Analysis

end
end

section

/-!
# Scalar estimates for localization of quadratic forms

The variables `q`, `qX`, and `qY` denote real
diagonal form values on a unit vector and its two localized pieces, while
`β` denotes the squared norm of the exterior piece. The norm partition is
already substituted as `‖Xu‖² = 1 - β`. These lemmas do not construct the
localization maps or assert their form-domain properties.
-/

namespace Spatial.Forms

/-- The exterior mass bound, allowing a defect in the global lower bound.
Only positivity of the exterior gap is needed for this part. -/
theorem exterior_mass_le_of_localization
    {E a d g ε β q qX qY : ℝ}
    (ha : 0 ≤ a) (hg : 0 < g)
    (hX : (E - a) * (1 - β) ≤ qX)
    (hY : (E + g) * β ≤ qY)
    (hq : q ≤ E + d) (hloc : qX + qY ≤ q + ε) :
    β ≤ (a + d + ε) / (a + g) := by
  apply (le_div_iff₀ (show 0 < a + g by linarith)).2
  nlinarith

/-- The normalized retained energy when the exterior energy is above the
energy of the original vector. -/
theorem retained_energy_le_of_localization
    {E g ε β q qX qY : ℝ}
    (hβ : 0 ≤ β) (hβlt : β < 1)
    (hq : q ≤ E + g) (hY : (E + g) * β ≤ qY)
    (hloc : qX + qY ≤ q + ε) :
    qX / (1 - β) ≤ q + ε / (1 - β) := by
  have hden : 0 < 1 - β := sub_pos.mpr hβlt
  apply (div_le_iff₀ hden).2
  have hcancel : ε / (1 - β) * (1 - β) = ε :=
    div_mul_cancel₀ ε (ne_of_gt hden)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hβ]

/-- The exact-bottom exterior mass estimate needs no comparison of the
energy excess `d` with the gap `g`. -/
theorem exterior_mass_le_of_exact_bottom
    {E d g ε β q qX qY : ℝ}
    (hg : 0 < g) (hX : E * (1 - β) ≤ qX)
    (hY : (E + g) * β ≤ qY)
    (hq : q ≤ E + d) (hloc : qX + qY ≤ q + ε) :
    β ≤ (d + ε) / g := by
  apply (le_div_iff₀ hg).2
  nlinarith

/-- Without an exterior gap, normalizing the retained vector costs an
additional `d * β / (1 - β)`. -/
theorem retained_energy_le_of_bottom_localization
    {E d ε β q qX qY : ℝ}
    (hβ : 0 ≤ β) (hβlt : β < 1)
    (hq : q ≤ E + d) (hY : E * β ≤ qY)
    (hloc : qX + qY ≤ q + ε) :
    qX / (1 - β) ≤ q + (d * β + ε) / (1 - β) := by
  have hden : 0 < 1 - β := sub_pos.mpr hβlt
  apply (div_le_iff₀ hden).2
  have hcancel : (d * β + ε) / (1 - β) * (1 - β) = d * β + ε :=
    div_mul_cancel₀ (d * β + ε) (ne_of_gt hden)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hβ]

end Spatial.Forms

end

section

noncomputable section
namespace Spatial.Analysis

theorem exactBottomLocalization_rate
    {E g D F τ β q qX qY : ℝ} (hg : 0 < g) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hsmall : 2*(D+F+1)*τ ≤ g)
    (hX : E*(1-β) ≤ qX) (hY : (E+g)*β ≤ qY)
    (hq : q ≤ E+D*τ) (hloc : qX+qY ≤ q+F*τ) :
    β ≤ (1/2:ℝ) ∧ qX/(1-β) ≤ E+(D+2*F)*τ := by
  have hmass := Spatial.Forms.exterior_mass_le_of_exact_bottom hg hX hY hq hloc
  have hfrac : (D*τ+F*τ)/g ≤ (1/2:ℝ) := by
    apply (div_le_iff₀ hg).mpr
    nlinarith only [hsmall,hτ]
  have hb : β ≤ (1/2:ℝ) := hmass.trans hfrac
  have hβlt : β < 1 := by linarith only [hb]
  have hqg : q ≤ E+g := by
    nlinarith only [hq,hsmall,hτ,mul_nonneg hD hτ,mul_nonneg hF hτ]
  have hret := Spatial.Forms.retained_energy_le_of_localization hβ hβlt hqg hY hloc
  have hden : 0 < 1-β := by linarith only [hb]
  have htwo : 1 ≤ 2*(1-β) := by linarith only [hb]
  have hprod := mul_le_mul_of_nonneg_right htwo (mul_nonneg hF hτ)
  have hratio : F*τ/(1-β) ≤ 2*F*τ := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hprod]
  refine ⟨hb,?_⟩
  nlinarith only [hret,hratio,hq]

end Spatial.Analysis

end
end

section

noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

theorem exists_inverseFourth_threshold (K g : ℝ) (hg : 0 < g) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ α : ℝ, A ≤ α → K*α⁻¹^4 ≤ g := by
  have hlim : Tendsto (fun α : ℝ => K*α⁻¹^4) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero] using
      (tendsto_inv_atTop_zero.pow 4).const_mul K
  have hev : ∀ᶠ α : ℝ in atTop, K*α⁻¹^4 < g := hlim (Iio_mem_nhds hg)
  obtain ⟨A,hA⟩ := eventually_atTop.mp hev
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro α hα
  exact (hA α ((le_max_right 1 A).trans hα)).le

end Spatial.Analysis

end
end
