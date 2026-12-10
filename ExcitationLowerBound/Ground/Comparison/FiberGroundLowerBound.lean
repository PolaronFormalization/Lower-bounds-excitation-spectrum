import ExcitationLowerBound.Electron.Localization.PhysicalEnergySublevels
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Ground.Comparison.PekarCoarsePreparedLowerBound
import ExcitationLowerBound.Ground.Quadrature.CoarseNormalizedPreparation
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.SquareRoot

/-!
# Fiber Ground Lower Bound
-/

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- source large-coupling coarse bottom estimate, from an actual normalized
cutoff state prepared relative to the same original variational bottom. -/
theorem exists_fullSpacePhysicalBottom_coarse_lower_large :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      StrongCoupling.Pekar.massEnergy 1-C*α⁻¹^2 ≤ fullSpacePhysicalBottom α ha := by
  obtain ⟨D,Ce,A0,hD,hCe,hA0,hprep⟩ := exists_coarseNormalizedPreparation
  obtain ⟨C,θ0,hC,hθ0,hcompare⟩ := pekarCoarse_prepared_lower_bound D hD
  obtain ⟨Aθ,hAθ,hsmall⟩ := exists_coarseCutoff_threshold θ0 hθ0
  refine ⟨C+Ce,max A0 Aθ,add_pos hC hCe,hA0.trans (le_max_left _ _),?_⟩
  intro α ha hlarge
  have hlarge0 : A0 ≤ α := (le_max_left _ _).trans hlarge
  have hlargeθ : Aθ ≤ α := (le_max_right _ _).trans hlarge
  obtain ⟨z,hz,hcut,hquad,hE⟩ := hprep α ha hlarge0
  have hlow := hcompare α (sharpQuadratureCutoffFraction α) ha z hz
    (coarseCutoff_number_scale_bounds α ha).1 (hsmall α hlargeθ) hcut hquad
  have hscaled := mul_le_mul_of_nonneg_left hlow (sq_nonneg α⁻¹)
  have hn : α ≠ 0 := by linarith only [ha]
  have hc : α⁻¹^2*α^2=1 := by field_simp [hn]
  rw [←mul_assoc,hc,one_mul] at hscaled
  nlinarith only [hscaled,hE]

private lemma coarse_lower_coefficient_compact (C0 R A α e : ℝ)
    (hC0 : 0 ≤ C0) (hR : 0 ≤ R) (ha : 1 ≤ α) (hαA : α ≤ A) :
    e-(C0+(|e|+R+1)*A^2)*α⁻¹^2 ≤ -R := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hn : α ≠ 0 := hp.ne'
  have hratio := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hαA 2) (sq_nonneg α⁻¹)
  have hc : α^2*α⁻¹^2=1 := by field_simp [hn]
  rw [hc] at hratio
  have hK : 0 ≤ |e|+R+1 := by positivity
  have hscale := mul_le_mul_of_nonneg_left hratio hK
  have hCscale := mul_nonneg hC0 (sq_nonneg α⁻¹)
  nlinarith only [hscale,hCscale,le_abs_self e]

/-- source full-space coarse lower bound on every original form input and
all alpha>=1. The compact coupling interval uses only crude coercivity;
no fiber/minimizing-band assertion or ground-bound-dependent cutoff is used. -/
theorem fullSpacePhysicalForm_coarse_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain),
      (StrongCoupling.Pekar.massEnergy 1-C*α⁻¹^2)*‖U.val‖^2 ≤
        (fullSpacePhysicalForm α ha (show freeFormOperator.domain from U)
          (show freeFormOperator.domain from U)).re := by
  obtain ⟨C0,A,hC0,hA,hlarge⟩ := exists_fullSpacePhysicalBottom_coarse_lower_large
  obtain ⟨R,hR,hcrude⟩ := fullSpacePhysicalForm_uniform_coercivity StrongCoupling.Pekar.hessianComplexBasis
  let C := C0+(|StrongCoupling.Pekar.massEnergy 1|+R+1)*A^2
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC0C : C0 ≤ C := by
    have hnon : 0 ≤ (|StrongCoupling.Pekar.massEnergy 1|+R+1)*A^2 := by positivity
    dsimp only [C]
    linarith only [hnon]
  refine ⟨C,hC,?_⟩
  intro α ha U
  by_cases hα : A ≤ α
  · have he := hlarge α ha hα
    have hcoef : StrongCoupling.Pekar.massEnergy 1-C*α⁻¹^2 ≤ StrongCoupling.Pekar.massEnergy 1-C0*α⁻¹^2 := by
      have h := mul_le_mul_of_nonneg_right hC0C (sq_nonneg α⁻¹)
      linarith only [h]
    exact (mul_le_mul_of_nonneg_right (hcoef.trans he) (sq_nonneg ‖U.val‖)).trans
      (fullSpacePhysicalBottom_lower_bound α ha U)
  · have hcoef := coarse_lower_coefficient_compact C0 R A α (StrongCoupling.Pekar.massEnergy 1)
      hC0.le hR.le ha (lt_of_not_ge hα).le
    have hco := hcrude α ha U
    have hpos : 0 ≤ (1/2:ℝ)*(‖freeMomentumModulus ⟨U.val,freeForm_momentum_mem
        (show freeFormOperator.domain from U)⟩‖^2+
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput U)‖^2) := by positivity
    have hlo : -R*‖U.val‖^2 ≤
        (fullSpacePhysicalForm α ha (show freeFormOperator.domain from U)
          (show freeFormOperator.domain from U)).re := by nlinarith only [hco,hpos]
    exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖U.val‖)).trans hlo

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- source original zero-momentum fiber coarse lower bound, on every
original common form input and all alpha>=1. The actual full coarse constant
is transported through the proved physical broad envelope and its limit. -/
theorem zeroMomentumPhysicalForm_coarse_lower_bound (b : HilbertBasis J ℂ OneBoson) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (u : (jointMomentumNumber b).domain),
      (StrongCoupling.Pekar.massEnergy 1-C*α⁻¹^2)*‖u.val‖^2 ≤ (zeroMomentumPhysicalForm b α ha u u).re := by
  obtain ⟨C,hC,hfull⟩ := fullSpacePhysicalForm_coarse_lower_bound
  exact ⟨C,hC,fun α ha u => broadEnvelope_lower_bound_transfer b α ha
    (StrongCoupling.Pekar.massEnergy 1-C*α⁻¹^2) (hfull α ha) u⟩

end Spatial.Analysis

end
end
