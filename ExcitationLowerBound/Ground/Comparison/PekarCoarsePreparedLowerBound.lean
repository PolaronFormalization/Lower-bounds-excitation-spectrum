import ExcitationLowerBound.Ground.Comparison.BochnerQuadraticFields
import ExcitationLowerBound.Ground.Comparison.ElectronGroundProjectionNaturality
import ExcitationLowerBound.Ground.Comparison.EnergyHilbertSquareCompletion
import ExcitationLowerBound.Ground.Comparison.PhysicalConstantFieldProducts
import ExcitationLowerBound.Ground.Displacement.UnshiftedCenteredSupport
import ExcitationLowerBound.Ground.Preparation.NumberHalfGraphNorm
import ExcitationLowerBound.Projection.PekarElectronEnergyFieldMap
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import StrongCoupling.Bogoliubov.QuadraticForm
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Eigenbasis
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Hessian.Trace
import StrongCoupling.Classical.Minimizers.Centered

/-!
# Pekar Coarse Prepared Lower Bound
-/

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Source square-completion step in the actual Hilbert space, followed
by exact original alpha scaling. The analytic identities/bound are explicit. -/
theorem electronSquare_scaled_lower_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (α C θ d q nU nQ qK I : ℝ) (ha : 1 ≤ α) (hd : 0 < d) (hdef : d=1-C*Real.sqrt θ)
    (E R : H) (hEq : q=‖E‖^2+α⁻¹^2*(nU+nQ)+I-2*α⁻¹*(inner ℂ E R).re)
    (hI : |I| ≤ C*Real.sqrt θ*‖E‖^2) (hR : ‖R‖^2=qK/4) :
    nU+nQ-qK/(4*d) ≤ α^2*q := by
  have hc := energyHilbert_cross_lower_bound d α⁻¹ hd E R
  rw [hR] at hc
  have hlo := (abs_le.mp hI).1
  have hde := congrArg (fun x : ℝ => x*‖E‖^2) hdef
  have hpre : α⁻¹^2*(nU+nQ)-(α⁻¹^2/d)*(qK/4) ≤ q := by
    nlinarith only [hc,hlo,hde,hEq]
  have hfrac : α⁻¹^2*(nU+nQ-qK/(4*d))=
      α⁻¹^2*(nU+nQ)-(α⁻¹^2/d)*(qK/4) := by field_simp [hd.ne']
  rw [←hfrac] at hpre
  have hmul := mul_le_mul_of_nonneg_left hpre (sq_nonneg α)
  have hn : α ≠ 0 := by linarith
  have hα : α^2*α⁻¹^2=1 := by rw [←mul_pow,mul_inv_cancel₀ hn,one_pow]
  rw [←mul_assoc,hα,one_mul] at hmul
  exact hmul

/-- source exact inverse error absorption with its sharp 4/2 field
coefficients, giving the stated constant 2C+C TrK. -/
theorem electronSquare_inverse_loss (C θ d t q n m : ℝ)
    (hC : 0 ≤ C) (hd : 0 < d) (ht : 0 ≤ t) (hq : 0 ≤ q) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (herr : d⁻¹-1 ≤ 2*C*Real.sqrt θ) (hqbound : q ≤ 4*n+2*t*m) :
    q/(4*d) ≤ q/4+(2*C+C*t)*Real.sqrt θ*(m+n) := by
  have he : q/(4*d)=q/4+(1/4:ℝ)*((d⁻¹-1)*q) := by field_simp [hd.ne']; ring
  have hdelta := mul_le_mul_of_nonneg_right herr hq
  have hbase : 2*n+t*m ≤ (2+t)*(m+n) := by nlinarith [mul_nonneg ht hn]
  have hcoef : 0 ≤ C*Real.sqrt θ := mul_nonneg hC (Real.sqrt_nonneg θ)
  have hsmall : 0 ≤ C*Real.sqrt θ/2 := by positivity
  calc
    _ = q/4+(1/4:ℝ)*((d⁻¹-1)*q) := he
    _ ≤ q/4+(1/4:ℝ)*((2*C*Real.sqrt θ)*q) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdelta (by norm_num : (0:ℝ) ≤ 1/4))
    _ = q/4+(C*Real.sqrt θ/2)*q := by ring
    _ ≤ q/4+(C*Real.sqrt θ/2)*(4*n+2*t*m) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hqbound hsmall)
    _ = q/4+(C*Real.sqrt θ)*(2*n+t*m) := by ring
    _ ≤ q/4+(C*Real.sqrt θ)*((2+t)*(m+n)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hbase hcoef)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

lemma pekarResponseEigenvalueWeight_le_one (i : Fin 3 ⊕ ℕ) : StrongCoupling.Pekar.responseEigenvalueWeight i ≤ 1 := by
  rcases i with j|n
  · exact le_rfl
  · exact (StrongCoupling.Pekar.internalResponseEigenvalue_lt_one n).le

/-- The OLD sharp source qK bound on the same original number graph,
with constants 4 and 2 and all three translation eigenvalues retained. -/
theorem pekarResponseFieldEnergy_le_number_trace (u : PhononNumberFormGraph) :
    weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight u ≤
      4*‖numberHalfMap u‖^2+2*(∑' i,StrongCoupling.Pekar.responseEigenvalueWeight i)*
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 := by
  simpa only [mul_one] using weightedFieldEnergy_le_number_trace StrongCoupling.Pekar.hessianComplexBasis
    StrongCoupling.Pekar.responseEigenvalueWeight (fun i => (pekarResponseEigenvalueWeight_pos i).le)
    StrongCoupling.Pekar.responseEigenvalueWeight_hasSum.summable 1 (by norm_num) pekarResponseEigenvalueWeight_le_one u

/-- source inverse-error absorption with the original qK and unscaled
original graph norm; the coefficient is exactly 2C+C TrK. -/
theorem pekarResponseFieldEnergy_inverse_loss (C θ d : ℝ) (hC : 0 ≤ C) (hd : 0 < d)
    (herr : d⁻¹-1 ≤ 2*C*Real.sqrt θ) (u : PhononNumberFormGraph) :
    weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight u/(4*d) ≤
      weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight u/4+
        (2*C+C*(∑' i,StrongCoupling.Pekar.responseEigenvalueWeight i))*Real.sqrt θ*‖u‖^2 := by
  have h := electronSquare_inverse_loss C θ d (∑' i,StrongCoupling.Pekar.responseEigenvalueWeight i)
    (weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight u)
    (‖numberHalfMap u‖^2) (‖numberDomainEmbedding (1/2) (by norm_num) u‖^2)
    hC hd (tsum_nonneg (fun i => (pekarResponseEigenvalueWeight_pos i).le))
    (weightedFieldEnergy_nonneg StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight
      (fun i => (pekarResponseEigenvalueWeight_pos i).le) StrongCoupling.Pekar.responseEigenvalueWeight_hasSum.summable u)
    (sq_nonneg _) (sq_nonneg _) herr (pekarResponseFieldEnergy_le_number_trace u)
  exact h.trans_eq (congrArg (fun x : ℝ =>
    weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight u/4+
      (2*C+C*(∑' i,StrongCoupling.Pekar.responseEigenvalueWeight i))*Real.sqrt θ*x) (numberHalfGraph_norm_sq u).symm)

end Spatial.Analysis

end
end

section

namespace Spatial.Analysis

/-- source small-parameter choice and inverse-error bound, with the
threshold fixed BEFORE all alpha, theta and states. -/
theorem exists_electronComparison_small_parameter (C : ℝ) (hC : 0 ≤ C) :
    ∃ θ0 : ℝ, 0 < θ0 ∧ θ0 ≤ 1 ∧ ∀ θ : ℝ, 0 ≤ θ → θ ≤ θ0 →
      (1/2:ℝ) ≤ 1-C*Real.sqrt θ ∧
      (1-C*Real.sqrt θ)⁻¹-1 ≤ 2*C*Real.sqrt θ := by
  let r := 2*(C+1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  let δ := r⁻¹
  have hδ : 0 < δ := inv_pos.mpr hr
  have hδ1 : δ ≤ 1 := (inv_le_one₀ hr).mpr hr1
  refine ⟨δ^2,sq_pos_of_pos hδ,?_,?_⟩
  · simpa only [one_pow] using pow_le_pow_left₀ hδ.le hδ1 2
  · intro θ hθ ht
    have hs0 : C*Real.sqrt (δ^2) ≤ 1/2 := by
      rw [Real.sqrt_sq hδ.le]
      change C/r ≤ 1/2
      apply (div_le_iff₀ hr).mpr
      dsimp [r]
      nlinarith
    have hs : C*Real.sqrt θ ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hC).trans hs0
    have hd : (1/2:ℝ) ≤ 1-C*Real.sqrt θ := by linarith
    refine ⟨hd,?_⟩
    let d := 1-C*Real.sqrt θ
    have hdp : 0 < d := by dsimp [d]; linarith
    have hi : d⁻¹-1=C*Real.sqrt θ/d := by
      dsimp [d]
      field_simp [hdp.ne']; ring
    change d⁻¹-1 ≤ _
    rw [hi]
    apply (div_le_iff₀ hdp).mpr
    have ht0 : 0 ≤ C*Real.sqrt θ := by positivity
    have hx := mul_le_mul_of_nonneg_left hd ht0
    dsimp [d] at *
    nlinarith

end Spatial.Analysis

end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
local notation "b" => occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis

/-- source exact original shifted form after actual P/Q and unscaled
number splitting, BEFORE dropping the original energy Hilbert square. -/
theorem pekarShiftedEnergy_projected_identity (α : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain) :
    (fullSpacePhysicalForm α ha
      (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)
      (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)).re-
      StrongCoupling.Pekar.massEnergy 1*‖U.val‖^2=
      ‖fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U)‖^2+
      α⁻¹^2*(‖numberHalfMap (pekarGroundNumberCoefficient U)‖^2+
        ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection U))‖^2)+
      physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField (pekarExcitedFormProjection U)-
      2*α⁻¹*(inner ℂ (fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U))
        (pekarElectronEnergyFieldMap (pekarGroundNumberCoefficient U))).re := by
  have h0 := pekarShiftedEnergy_identity b α ha U
  have he := (fullFormElectronEnergyCoordinates_projected_norm_sq b U).symm
  have hn := pekarProjection_numberHalf_norm_sq U
  have hi := physicalShiftedInteraction_energy_cross α ha U
  have hparts := congrArg₂ (fun e n : ℝ => e+α⁻¹^2*n) he hn
  have hall := congrArg₂ (fun x y : ℝ => x+y) hparts hi
  exact h0.trans (hall.trans (by ring))

/-- The fixed source error coefficient 2C0+C0 TrK. -/
def pekarElectronSquareErrorConstant : ℝ :=
  2*pekarElectronDiagonalFieldConstant+
    pekarElectronDiagonalFieldConstant*(∑' i,StrongCoupling.Pekar.responseEigenvalueWeight i)

lemma pekarElectronSquareErrorConstant_pos : 0 < pekarElectronSquareErrorConstant := by
  have htrace : 0 ≤ ∑' i,StrongCoupling.Pekar.responseEigenvalueWeight i :=
    tsum_nonneg (fun i => (pekarResponseEigenvalueWeight_pos i).le)
  have hc := pekarElectronDiagonalFieldConstant_pos
  unfold pekarElectronSquareErrorConstant
  nlinarith [mul_nonneg hc.le htrace]

/-- source ElectronSquareCompletion, with actual original P/Q states,
original Weyl-shifted singular form, exact unscaled number operators and
qK, and constants BEFORE alpha/theta/states. NO energy bound is assumed. -/
theorem pekarFullElectron_square_completion :
    ∃ C θ0 : ℝ, 0 < C ∧ 0 < θ0 ∧ ∀ (α θ : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain),
      α⁻¹^2 ≤ θ → θ ≤ θ0 → (cutoff Sector ⌊θ*α^2⌋₊).compLp U.val=U.val →
      ‖numberHalfMap (pekarGroundNumberCoefficient U)‖^2-
        weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight (pekarGroundNumberCoefficient U)/4+
        ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection U))‖^2-
        C*Real.sqrt θ*‖pekarGroundNumberCoefficient U‖^2 ≤
      α^2*((fullSpacePhysicalForm α ha
        (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)
        (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)).re-
          StrongCoupling.Pekar.massEnergy 1*‖U.val‖^2) := by
  obtain ⟨θ0,hθ0,_hθ01,hsmall⟩ := exists_electronComparison_small_parameter
    pekarElectronDiagonalFieldConstant pekarElectronDiagonalFieldConstant_pos.le
  refine ⟨pekarElectronSquareErrorConstant,θ0,pekarElectronSquareErrorConstant_pos,hθ0,?_⟩
  intro α θ ha U ht hθ hcut
  have ht0 : 0 ≤ θ := (sq_nonneg α⁻¹).trans ht
  obtain ⟨hdhalf,herr⟩ := hsmall θ ht0 hθ
  let d := 1-pekarElectronDiagonalFieldConstant*Real.sqrt θ
  have hd : 0 < d := by dsimp [d]; linarith
  let s := pekarGroundNumberCoefficient U
  let Q := pekarExcitedFormProjection U
  let qK := weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight s
  let E := fullFormElectronEnergyCoordinates b Q
  let R := pekarElectronEnergyFieldMap s
  let q := (fullSpacePhysicalForm α ha
    (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)
    (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)).re-
      StrongCoupling.Pekar.massEnergy 1*‖U.val‖^2
  have hR : ‖R‖^2=qK/4 :=
    (pekarElectronEnergyFieldMap_norm_sq s).trans (by dsimp [qK]; ring)
  have hcore := electronSquare_scaled_lower_bound α pekarElectronDiagonalFieldConstant θ d q
    (‖numberHalfMap s‖^2) (‖physicalNumberPower (1/2) (uniformRootInput Q)‖^2) qK
    (physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField Q) ha hd rfl E R
    (pekarShiftedEnergy_projected_identity α ha U)
    (pekarExcited_shiftedInteraction_diagonal_bound α θ ha ht U hcut) hR
  have hloss := pekarResponseFieldEnergy_inverse_loss pekarElectronDiagonalFieldConstant θ d
    pekarElectronDiagonalFieldConstant_pos.le hd herr s
  change qK/(4*d) ≤ qK/4+pekarElectronSquareErrorConstant*Real.sqrt θ*‖s‖^2 at hloss
  have hbase : ‖numberHalfMap s‖^2-qK/4+
      ‖physicalNumberPower (1/2) (uniformRootInput Q)‖^2-
      pekarElectronSquareErrorConstant*Real.sqrt θ*‖s‖^2 ≤
      ‖numberHalfMap s‖^2+‖physicalNumberPower (1/2) (uniformRootInput Q)‖^2-qK/(4*d) := by
    linarith only [hloss]
  exact hbase.trans hcore

end Spatial.Analysis

end
end

section

noncomputable section
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Source coarse comparison on the original full form domain. The
quadrature premise is supplied by coarseTranslationQuadrature on the
normalized prepared state; it is not a ground-energy premise. -/
theorem pekarElectron_coarse_comparison :
    ∃ C θ0 : ℝ, 0 < C ∧ 0 < θ0 ∧ ∀ (α θ D : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain),
      α⁻¹^2 ≤ θ → θ ≤ θ0 → (cutoff Sector ⌊θ*α^2⌋₊).compLp U.val=U.val →
      (1/4:ℝ)*pekarTranslationFieldForm (uniformRootInput U) ≤
        D+D*Real.sqrt θ*‖physicalNumberPower (1/2) (uniformRootInput U)‖^2 →
      pekarQuadraticEnergy (pekarGroundNumberCoefficient U)-D-
        C*Real.sqrt θ*‖pekarGroundNumberCoefficient U‖^2-
        D*Real.sqrt θ*‖numberHalfMap (pekarGroundNumberCoefficient U)‖^2+
        (1-D*Real.sqrt θ)*
          ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection U))‖^2 ≤
      α^2*((fullSpacePhysicalForm α ha
        (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)
        (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)).re-
          StrongCoupling.Pekar.massEnergy 1*‖U.val‖^2) := by
  obtain ⟨C,θ0,hC,hθ0,hcompare⟩ := pekarFullElectron_square_completion
  refine ⟨C,θ0,hC,hθ0,?_⟩
  intro α θ D ha U ht hθ hc hquad
  have h := hcompare α θ ha U ht hθ hc
  have hproj := mul_le_mul_of_nonneg_left (pekarGroundNumberCoefficient_translation_le U)
    (by norm_num : 0 ≤ (1/4:ℝ))
  have hfield := pekarResponseFieldEnergy_translation_split (pekarGroundNumberCoefficient U)
  have hnumber := pekarProjection_numberHalf_norm_sq U
  have hsmall := hproj.trans hquad
  rw [hnumber] at hsmall
  rw [hfield] at h
  unfold pekarQuadraticEnergy numberQuadraticEnergy
  nlinarith only [h,hfield,hnumber,hsmall]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original Fock value of u_z has no more mass than z. -/
theorem pekarGroundNumberCoefficient_mass_le (U : FreeFormDomain) :
    ‖numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U)‖ ≤ ‖U.val‖ := by
  rw [pekarGroundNumberCoefficient_embedding]
  exact electronGroundProductLift_adjoint_norm_le _ StrongCoupling.Pekar.centeredMinimizer_mass _

lemma pekarGroundNumberCoefficient_mass_sq_le_one (U : FreeFormDomain) (hU : ‖U.val‖=1) :
    ‖numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U)‖^2 ≤ 1 := by
  have h := pekarGroundNumberCoefficient_mass_le U
  rw [hU] at h
  nlinarith [norm_nonneg (numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U))]

end Spatial.Analysis

end
end

section

namespace Spatial.Analysis

/-- Source coarse absorption: both number terms stay nonnegative at a fixed
small square-root cutoff; only the trace and mass errors remain. -/
lemma coarseElectronComparison_absorption
    {E B q n p m r Ce Cq T w : ℝ}
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hm : 0 ≤ m) (hmone : m ≤ 1)
    (hr : 0 ≤ r) (hrone : r ≤ 1) (hCe : 0 ≤ Ce) (hT : 0 ≤ T)
    (hsmall : (Ce+Cq)*r ≤ w) (hsmallQ : Cq*r ≤ 1)
    (hcoercive : w*n-T/2*m ≤ B)
    (hquadrature : q/4 ≤ Cq+Cq*r*(n+p))
    (hcompare : B-q/4+p-Ce*r*(n+m) ≤ E) :
    -(Cq+T/2+Ce) ≤ E := by
  have hnumber := mul_nonneg (sub_nonneg.mpr hsmall) hn
  have hQ := mul_nonneg (sub_nonneg.mpr hsmallQ) hp
  have hmass := mul_nonneg (add_nonneg (div_nonneg hT (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg hCe hr)) (sub_nonneg.mpr hmone)
  have herr := mul_nonneg hCe (sub_nonneg.mpr hrone)
  nlinarith only [hnumber,hQ,hmass,herr,hcoercive,hquadrature,hcompare]

end Spatial.Analysis

end

section

noncomputable section
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Source coarse absorption on a normalized original state with the actual
coarse quadrature estimate. The next preparation theorem supplies that
estimate; all small-cutoff constants here precede alpha and the state. -/
theorem pekarCoarse_prepared_lower_bound (D : ℝ) (hD : 0 < D) :
    ∃ C θ1 : ℝ, 0 < C ∧ 0 < θ1 ∧ ∀ (α θ : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain),
      ‖U.val‖=1 → α⁻¹^2 ≤ θ → θ ≤ θ1 →
      (cutoff Sector ⌊θ*α^2⌋₊).compLp U.val=U.val →
      (1/4:ℝ)*pekarTranslationFieldForm (uniformRootInput U) ≤
        D+D*Real.sqrt θ*‖physicalNumberPower (1/2) (uniformRootInput U)‖^2 →
      -C ≤ α^2*(constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) U-StrongCoupling.Pekar.massEnergy 1) := by
  obtain ⟨Ce,θ0,hCe,hθ0,hcompare⟩ := pekarFullElectron_square_completion
  let w := StrongCoupling.Pekar.internalHessianFrequency^2
  have hw : 0 < w := sq_pos_of_pos StrongCoupling.Pekar.internalHessianFrequency_pos
  obtain ⟨θn,hθn,hθn1,hnsmall⟩ := exists_electronComparison_small_parameter ((Ce+D)/w)
    (div_nonneg (add_nonneg hCe.le hD.le) hw.le)
  obtain ⟨θq,hθq,hθq1,hqsmall⟩ := exists_electronComparison_small_parameter D hD.le
  let θ1 := min θ0 (min θn θq)
  have hθ1 : 0 < θ1 := lt_min hθ0 (lt_min hθn hθq)
  have hT : 0 ≤ StrongCoupling.Bogoliubov.quadraticTrace := tsum_nonneg (fun n => (StrongCoupling.Pekar.internalResponseEigenvalue_pos n).le)
  let C := D+StrongCoupling.Bogoliubov.quadraticTrace/2+Ce
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,θ1,hC,hθ1,?_⟩
  intro α θ ha U hU ht hθ hc hquad
  have hθ0' : θ ≤ θ0 := hθ.trans (min_le_left _ _)
  have hθn' : θ ≤ θn := hθ.trans ((min_le_right θ0 (min θn θq)).trans (min_le_left θn θq))
  have hθq' : θ ≤ θq := hθ.trans ((min_le_right θ0 (min θn θq)).trans (min_le_right θn θq))
  have hθnonneg : 0 ≤ θ := (sq_nonneg α⁻¹).trans ht
  have hn := (hnsmall θ hθnonneg hθn').1
  have hq := (hqsmall θ hθnonneg hθq').1
  have hroot : Real.sqrt θ ≤ 1 := by
    have h := Real.sqrt_le_sqrt (hθn'.trans hθn1)
    simpa only [Real.sqrt_one] using h
  have hn' : (Ce+D)*Real.sqrt θ ≤ w := by
    have hx : ((Ce+D)*Real.sqrt θ)/w ≤ 1 := by
      have he : ((Ce+D)*Real.sqrt θ)/w=((Ce+D)/w)*Real.sqrt θ := by ring
      rw [he]
      linarith only [hn]
    simpa only [one_mul] using (div_le_iff₀ hw).mp hx
  have hq' : D*Real.sqrt θ ≤ 1 := by linarith only [hq]
  have hcomp := hcompare α θ ha U ht hθ0' hc
  have hf := pekarResponseFieldEnergy_translation_split (pekarGroundNumberCoefficient U)
  rw [hf] at hcomp
  have hgraph := numberHalfGraph_norm_sq (pekarGroundNumberCoefficient U)
  rw [hgraph] at hcomp
  have hB := pekarQuadraticEnergy_lower (pekarGroundNumberCoefficient U)
  have hmass := pekarGroundNumberCoefficient_mass_sq_le_one U hU
  have hquad' := (mul_le_mul_of_nonneg_left (pekarGroundNumberCoefficient_translation_le U)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans hquad
  rw [pekarProjection_numberHalf_norm_sq U] at hquad'
  have hcoarse : pekarQuadraticEnergy (pekarGroundNumberCoefficient U)-
      (∑ j : Fin 3, ‖ordinaryFieldHalfMap (pekarComplexTranslationMode j)
        (pekarGroundNumberCoefficient U)‖^2)/4+
      ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection U))‖^2-
      Ce*Real.sqrt θ*(‖numberHalfMap (pekarGroundNumberCoefficient U)‖^2+
        ‖numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U)‖^2) ≤
      α^2*(constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) U-StrongCoupling.Pekar.massEnergy 1) := by
    rw [hU,one_pow,mul_one] at hcomp
    unfold pekarQuadraticEnergy numberQuadraticEnergy constantWeylPhysicalEnergy
    nlinarith only [hcomp]
  have hquad'' : (∑ j : Fin 3, ‖ordinaryFieldHalfMap (pekarComplexTranslationMode j)
      (pekarGroundNumberCoefficient U)‖^2)/4 ≤
      D+D*Real.sqrt θ*(‖numberHalfMap (pekarGroundNumberCoefficient U)‖^2+
        ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection U))‖^2) := by
    nlinarith only [hquad']
  have hB' : w*‖numberHalfMap (pekarGroundNumberCoefficient U)‖^2-
      StrongCoupling.Bogoliubov.quadraticTrace/2*
        ‖numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U)‖^2 ≤
      pekarQuadraticEnergy (pekarGroundNumberCoefficient U) := by
    dsimp only [w]
    nlinarith only [hB]
  exact coarseElectronComparison_absorption (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hmass
    (Real.sqrt_nonneg θ) hroot hCe.le hT hn' hq' hB' hquad'' hcoarse

end Spatial.Analysis

end
end
