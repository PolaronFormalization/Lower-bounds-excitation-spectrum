import ExcitationLowerBound.Coherent.Measure.MomentumCubeCoherentBasis
import ExcitationLowerBound.Moments.ConcentrationRateBudget
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Classical.Stability.Field
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction
import StrongCoupling.Spatial.Probability.FiniteQuantizerSampling

/-!
# Probability Quadratic Bounds
-/

section

/-! Exact real-power scales from the concentration construction. -/
noncomputable section
namespace Spatial.Analysis

def concentrationLength (α : ℝ) : ℝ := α ^ (2 / 29 : ℝ)
def concentrationCutoff (α : ℝ) : ℝ := α ^ (8 / 29 : ℝ)
def concentrationMesh (α : ℝ) : ℝ := α ^ (-10 / 29 : ℝ)
def concentrationRate (α : ℝ) : ℝ := α ^ (-2 / 29 : ℝ)
def concentrationEnergyRate (α : ℝ) : ℝ := α ^ (-4 / 29 : ℝ)

theorem concentration_scales_admissible (α : ℝ) (hα : 1 ≤ α) :
    1 ≤ concentrationLength α ∧ 1 ≤ concentrationCutoff α ∧
    0 < concentrationMesh α ∧ concentrationMesh α ≤ concentrationCutoff α ∧
    0 < concentrationRate α ∧ concentrationRate α ≤ 1 ∧
    0 < concentrationEnergyRate α ∧ concentrationEnergyRate α ≤ concentrationRate α := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one hα
  refine ⟨Real.one_le_rpow hα (by norm_num), Real.one_le_rpow hα (by norm_num),
    Real.rpow_pos_of_pos hp _, Real.rpow_le_rpow_of_exponent_le hα (by norm_num),
    Real.rpow_pos_of_pos hp _, ?_, Real.rpow_pos_of_pos hp _,
    Real.rpow_le_rpow_of_exponent_le hα (by norm_num)⟩
  change α ^ (-2 / 29 : ℝ) ≤ 1
  simpa using Real.rpow_le_rpow_of_exponent_le hα (show (-2 / 29 : ℝ) ≤ 0 by norm_num)

theorem concentration_energy_rate_square (α : ℝ) (hα : 0 ≤ α) :
    concentrationRate α ^ 2 = concentrationEnergyRate α := by
  unfold concentrationRate concentrationEnergyRate
  rw [← Real.rpow_mul_natCast hα]
  norm_num

theorem concentration_geometry (α : ℝ) (hα : 1 ≤ α) :
    (concentrationLength α)⁻¹ ^ 2 + 1 / Real.sqrt (concentrationCutoff α) +
      concentrationLength α * concentrationMesh α * Real.sqrt (concentrationCutoff α) =
      3 * concentrationEnergyRate α := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hs : Real.sqrt (concentrationCutoff α) = α ^ (4 / 29 : ℝ) := by
    unfold concentrationCutoff
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
    norm_num
  have h1 : (concentrationLength α)⁻¹ ^ 2 = concentrationEnergyRate α := by
    unfold concentrationLength concentrationEnergyRate
    rw [← Real.rpow_neg hp.le, ← Real.rpow_mul_natCast hp.le]
    norm_num
  have h2 : 1 / Real.sqrt (concentrationCutoff α) = concentrationEnergyRate α := by
    rw [hs, one_div, ← Real.rpow_neg hp.le]
    norm_num [concentrationEnergyRate]
  have h3 : concentrationLength α * concentrationMesh α * Real.sqrt (concentrationCutoff α) =
      concentrationEnergyRate α := by
    rw [hs]
    unfold concentrationLength concentrationMesh concentrationEnergyRate
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    norm_num
  rw [h1, h2, h3]
  ring

theorem concentration_dimension_rate (α : ℝ) (hα : 1 ≤ α) :
    (momentumCubeModeCount (concentrationCutoff α) (concentrationMesh α)
      (lt_of_lt_of_le zero_lt_one (concentration_scales_admissible α hα).2.1) : ℝ) * α⁻¹ ^ 2 ≤
      125 * concentrationEnergyRate α := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one hα
  obtain ⟨hL, hΛ, hh, hhΛ, hr, hr1, hs, hsr⟩ := concentration_scales_admissible α hα
  have hratio : concentrationCutoff α / concentrationMesh α = α ^ (18 / 29 : ℝ) := by
    unfold concentrationCutoff concentrationMesh
    rw [← Real.rpow_sub hp]
    norm_num
  have hR : 1 ≤ α ^ (18 / 29 : ℝ) := Real.one_le_rpow hα (by norm_num)
  have hcount := momentumCubeModeCount_le (concentrationCutoff α) (concentrationMesh α)
    (lt_of_lt_of_le zero_lt_one hΛ) hh
  rw [mul_div_assoc, hratio] at hcount
  have hc : (2 * α ^ (18 / 29 : ℝ) + 3) ^ 3 ≤ (5 * α ^ (18 / 29 : ℝ)) ^ 3 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hpow : α⁻¹ ^ 2 = α ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hp.le, Real.rpow_two, inv_pow]
  calc
    _ ≤ (5 * α ^ (18 / 29 : ℝ)) ^ 3 * α⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right (hcount.trans hc) (sq_nonneg _)
    _ = 125 * concentrationEnergyRate α := by
      rw [hpow, mul_pow, ← Real.rpow_mul_natCast hp.le]
      rw [mul_assoc, ← Real.rpow_add hp]
      norm_num [concentrationEnergyRate]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem concentration_inverse_rate (α : ℝ) (hα : 1 ≤ α) :
    α⁻¹^2 ≤ concentrationEnergyRate α := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hi : α⁻¹^2 = α ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hp.le, Real.rpow_two, inv_pow]
  rw [hi]
  exact Real.rpow_le_rpow_of_exponent_le hα (by norm_num)

theorem concentration_polynomial_error_rate (K τ ε r q x d c p o Cs A : ℝ)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq : 0 ≤ q) (hqb : q ≤ ε+K*r^2)
    (hx : x ≤ r^2) (hd : d ≤ 125*r^2)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (ho : 0 ≤ o) (hs : 0 ≤ Cs) (hA : 0 ≤ A) :
    c*x*A+p*A*Real.sqrt q+o*A*d+Cs*A*(Real.sqrt (q/τ)+r) ≤
      (c+p*Real.sqrt (1+K)+125*o+Cs*(Real.sqrt (1/τ+K/τ)+1))*A*
        max (Real.sqrt ε) r := by
  obtain ⟨hlin,hsqrt,hsel,hrsq⟩ := concentration_rate_budget K τ ε r q
    hK hτ hε hε1 hr hr1 hq hqb
  let δ := max (Real.sqrt ε) r
  have hx' : x ≤ δ := hx.trans hrsq
  have hd' : d ≤ 125*δ := hd.trans (by gcongr)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' hc) hA
  have h2 := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hp hA)
  have h3 := mul_le_mul_of_nonneg_left hd' (mul_nonneg ho hA)
  have h4 := mul_le_mul_of_nonneg_left hsel (mul_nonneg hs hA)
  dsimp only [δ] at h1 h3
  nlinarith only [h1,h2,h3,h4]

theorem concentration_shift_error_rate (K τ ε r q d Cs h : ℝ)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq : 0 ≤ q) (hqb : q ≤ ε+K*r^2)
    (hd : d ≤ 125*r^2) (hs : 0 ≤ Cs) (hh : 0 ≤ h) :
    q+2*h*Real.sqrt q+d+Cs*(Real.sqrt (q/τ)+r) ≤
      (1+K+2*h*Real.sqrt (1+K)+125+Cs*(Real.sqrt (1/τ+K/τ)+1))*
        max (Real.sqrt ε) r := by
  obtain ⟨hlin,hsqrt,hsel,hrsq⟩ := concentration_rate_budget K τ ε r q
    hK hτ hε hε1 hr hr1 hq hqb
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hrsq (by norm_num : (0:ℝ) ≤ 125))
  have h1 := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2*h by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsel hs
  nlinarith only [hlin,hd',h1,h2]

end Spatial.Analysis

end
end

section

/-! Simultaneous concentration for the original physical cutoff form vector.
The probability measure is chosen before all degrees and bounded Borel kernels. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {K : Type*}

def concentrationDegreeRateConstant (k : ℕ) (C K Cs τ : ℝ) : ℝ :=
  (k.choose 2:ℝ)*C^(k-1) +
    (2*Real.sqrt (k:ℝ)*C^((k:ℝ)-1/2))*Real.sqrt (1+K) +
    125*coherentOrderingErrorConstant k C 125 + Cs*(Real.sqrt (1/τ+K/τ)+1)

def concentrationShiftRateConstant (K Cs τ h : ℝ) : ℝ :=
  1+K+2*h*Real.sqrt (1+K)+125+Cs*(Real.sqrt (1/τ+K/τ)+1)

theorem simultaneousPekarConcentration_cutoff (B : HilbertBasis K ℂ OneBoson)
    (M : ℕ) (hM : 1 ≤ M) (C₀ : ℝ) (hC : 0 ≤ C₀) (ref : OneBoson) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      ∃ μ : Measure Spatial.EuclideanSpace3, IsProbabilityMeasure μ ∧
        (∀ (k : ℕ), k+1 ≤ M → ∀ (F : Coordinates (k+1) → ℝ) (hF : Measurable F)
          (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A),
          Integrable (fun q => fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) μ ∧
          |(⟪(u.val : ElectronPhononSpace),
            (empiricalPolynomialCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume (u.val : ElectronPhononSpace)⟫_ℂ).re -
            (∫ q, fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField) ∂μ)| ≤
          C*A*max (Real.sqrt ε) (concentrationRate α)) ∧
        (∃ w : (physicalNumberPower (1/2)).domain,
          w.val = (fiberWeylUnitary (fun _ => (α:ℂ) • ref) stronglyMeasurable_const).symm u.val ∧
          Integrable (fun q => ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-ref‖^2) μ ∧
          |(α^2)⁻¹*‖physicalNumberPower (1/2) w‖^2 -
            (∫ q, ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-ref‖^2 ∂μ)| ≤
          C*max (Real.sqrt ε) (concentrationRate α)) := by
  obtain ⟨Ce,Cs,hCe,hCs,hbudget⟩ := simultaneousConcentrationBudget B M hM C₀ 125 hC ref
  let K0 := 3*Ce+125
  let τ := StrongCoupling.Pekar.fieldStabilityConstant
  have hK : 0 ≤ K0 := by dsimp only [K0]; positivity
  have hτ : 0 < τ := StrongCoupling.Pekar.global_field_stability.1
  let coeff := fun n : ℕ => concentrationDegreeRateConstant (n+1) C₀ K0 Cs τ
  let S := ∑ n ∈ Finset.range M, |coeff n|
  let H := concentrationShiftRateConstant K0 Cs τ ‖ref‖
  let C := 1+S+|H|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hCp : 0 < C := by dsimp only [C]; linarith only [hS,abs_nonneg H]
  have hcoeff (n : ℕ) (hn : n+1 ≤ M) : coeff n ≤ C := by
    have hs : |coeff n| ≤ S := Finset.single_le_sum (s := Finset.range M) (f := fun n => |coeff n|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (show n < M by omega))
    dsimp only [C]
    linarith only [le_abs_self (coeff n),hs,abs_nonneg H]
  have hHC : H ≤ C := by
    dsimp only [C]
    linarith only [le_abs_self H,hS]
  refine ⟨C,hCp,?_⟩
  intro α hα ε hε0 hε1 N hN u hunit hcut henergy
  obtain ⟨hL,hΛ,hh,hhΛ,hr,hr1,hs,hsr⟩ := concentration_scales_admissible α hα
  obtain ⟨J,b,hb⟩ := exists_momentumCubeCoherentBasis (concentrationCutoff α) (concentrationMesh α)
    (lt_of_lt_of_le zero_lt_one hΛ) hh
  let d := momentumCubeModeCount (concentrationCutoff α) (concentrationMesh α)
    (lt_of_lt_of_le zero_lt_one hΛ)
  have hd : (d:ℝ)*α⁻¹^2 ≤ 125*concentrationEnergyRate α := concentration_dimension_rate α hα
  have hD : (d:ℝ)*α⁻¹^2 ≤ 125 := hd.trans (by nlinarith only [hsr,hr1])
  let Q := ε+Ce*((concentrationLength α)⁻¹^2+1/Real.sqrt (concentrationCutoff α)+
    concentrationLength α*concentrationMesh α*Real.sqrt (concentrationCutoff α)) + (d:ℝ)*(α^2)⁻¹
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    rw [concentration_geometry α hα]
    positivity
  have hQb : Q ≤ ε+K0*(concentrationRate α)^2 := by
    dsimp only [Q,K0]
    rw [concentration_geometry α hα, concentration_energy_rate_square α (by linarith)]
    have hd' : (d:ℝ)*(α^2)⁻¹ ≤ 125*concentrationEnergyRate α := by simpa only [inv_pow] using hd
    nlinarith only [hd']
  have hds : (d:ℝ)*α⁻¹^2 ≤ 125*(concentrationRate α)^2 := by
    simpa only [concentration_energy_rate_square α (by linarith)] using hd
  have hxs : α⁻¹^2 ≤ (concentrationRate α)^2 := by
    simpa only [concentration_energy_rate_square α (by linarith)] using concentration_inverse_rate α hα
  obtain ⟨μ,hprob,hpoly,hshift⟩ := hbudget J α (concentrationCutoff α) (concentrationMesh α)
    (concentrationLength α) ε (concentrationRate α) hα hΛ hh hhΛ hL hε0 hε1 hr b hb hD N hN u hunit hcut henergy
  have hδ : 0 ≤ max (Real.sqrt ε) (concentrationRate α) := (Real.sqrt_nonneg ε).trans (le_max_left _ _)
  refine ⟨μ,hprob,?_,?_⟩
  · intro k hk F hF A hA hbound
    have hp := hpoly k hk F hF A hA hbound
    refine ⟨hp.1,hp.2.trans ?_⟩
    have hc : 0 ≤ ((k+1).choose 2:ℝ)*C₀^((k+1)-1) := by positivity
    have hcomp : 0 ≤ 2*Real.sqrt ((k+1:ℕ):ℝ)*C₀^(((k+1:ℕ):ℝ)-1/2) := by positivity
    have hrate := concentration_polynomial_error_rate K0 τ ε (concentrationRate α) Q
      (α⁻¹^2) ((d:ℝ)*α⁻¹^2) (((k+1).choose 2:ℝ)*C₀^((k+1)-1))
      (2*Real.sqrt ((k+1:ℕ):ℝ)*C₀^(((k+1:ℕ):ℝ)-1/2))
      (coherentOrderingErrorConstant (k+1) C₀ 125) Cs A
      hK hτ hε0 hε1 hr.le hr1 hQ hQb hxs hds hc hcomp
      (coherentOrderingErrorConstant_nonneg _ _ _ hC) hCs.le hA
    have hrate' : empiricalCollisionConstant (k+1) C₀ α A +
        2*Real.sqrt ((k+1:ℕ):ℝ)*C₀^(((k+1:ℕ):ℝ)-1/2)*A*Real.sqrt Q +
        coherentOrderingErrorConstant (k+1) C₀ 125*A*((d:ℝ)*α⁻¹^2) +
        Cs*A*(Real.sqrt (Q/τ)+concentrationRate α) ≤
        coeff k*A*max (Real.sqrt ε) (concentrationRate α) := by
      simpa only [coeff,concentrationDegreeRateConstant,empiricalCollisionConstant,inv_pow] using hrate
    exact hrate'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoeff k hk) hA) hδ)
  · obtain ⟨w,hw,hi,hshift⟩ := hshift
    refine ⟨w,hw,hi,hshift.trans ?_⟩
    have hd' : (d:ℝ)*(α^2)⁻¹ ≤ 125*(concentrationRate α)^2 := by simpa only [inv_pow] using hds
    have hrate := concentration_shift_error_rate K0 τ ε (concentrationRate α) Q
      ((d:ℝ)*(α^2)⁻¹) Cs ‖ref‖ hK hτ hε0 hε1 hr.le hr1 hQ hQb hd' hCs.le (norm_nonneg _)
    exact hrate.trans (mul_le_mul_of_nonneg_right hHC hδ)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable {K : Type*}

/-- Polynomial moment concentration against the actual original Born law for
translation-invariant tests. One uniform constant precedes all kernels/states.
The original common center law is used, then eliminated only by PROVED kernel
translation invariance; it is never identified with the Born law. -/
theorem invariantPolynomialConcentration (B : HilbertBasis K ℂ OneBoson)
    (M : ℕ) (hM : 1 ≤ M) (C₀ : ℝ) (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      IsProbabilityMeasure (jointConfigurationMeasure u.val) ∧
      ∀ (k : ℕ), 1 ≤ k → k ≤ M → ∀ (F : Coordinates k → ℝ) (hF : Measurable F),
      (∀ (Y : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => Y i+q) = F Y) →
      ∀ (A : ℝ) (hA : 0 ≤ A), (∀ z, |F z| ≤ A) →
      Integrable (fun c : JointConfiguration => densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2))
        (jointConfigurationMeasure u.val) ∧
      |(∫ c : JointConfiguration, densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)
          ∂jointConfigurationMeasure u.val)-
        (‖StrongCoupling.Pekar.centeredField‖^2)^k*densityPolynomialObservable F pekarProbabilityDensity| ≤
        C*A*max (Real.sqrt ε) (concentrationRate α) := by
  obtain ⟨C,hCp,hconc⟩ := simultaneousPekarConcentration_cutoff B M hM C₀ hC (0:OneBoson)
  refine ⟨C,hCp,?_⟩
  intro α hα ε hε0 hε1 N hN u hunit hcut henergy
  obtain ⟨μ,hprob,hpoly,hshift⟩ := hconc α hα ε hε0 hε1 N hN u hunit hcut henergy
  let := hprob
  refine ⟨jointConfigurationMeasure_isProbability u.val hunit,?_⟩
  intro k hk hkM F hF hInv A hA hbound
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hp := hpoly j hkM F hF A hA hbound
  have hE := jointConfiguration_empirical_expectation α A (j+1) N F hF hA hbound u.val hcut
  have hInner : (⟪(u.val : ElectronPhononSpace),
      (empiricalPolynomialCutoffAction α A (j+1) N F hF hA hbound).compLpL 2 volume (u.val : ElectronPhononSpace)⟫_ℂ).re =
      ∫ c : JointConfiguration, densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)
        ∂jointConfigurationMeasure u.val := hE.2
  have hRef (q : Spatial.EuclideanSpace3) : fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField) =
      (‖StrongCoupling.Pekar.centeredField‖^2)^(j+1)*densityPolynomialObservable F pekarProbabilityDensity :=
    (fieldDensityPolynomial_translation_invariant F hF hInv StrongCoupling.Pekar.centeredField q).trans
      (pekarDensityPolynomial_probability F)
  have hIntegral : (∫ q : Spatial.EuclideanSpace3, fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField) ∂μ) =
      (‖StrongCoupling.Pekar.centeredField‖^2)^(j+1)*densityPolynomialObservable F pekarProbabilityDensity := by
    simp_rw [hRef]
    simp only [integral_const,probReal_univ,one_smul]
  refine ⟨hE.1,?_⟩
  simpa only [hInner,hIntegral] using hp.2

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis
variable {X : Type*} [MeasurableSpace X]

theorem probability_abs_integral_le_sqrt_square (ν : Measure X) [IsProbabilityMeasure ν]
    (f : X → ℝ) (hf : MemLp f 2 ν) :
    Integrable (fun x => |f x|) ν ∧ (∫ x, |f x| ∂ν) ≤ Real.sqrt (∫ x, f x^2 ∂ν) := by
  have hW : MemLp (fun x => |f x|) 2 ν := by simpa only [Real.norm_eq_abs] using hf.norm
  refine ⟨hW.integrable (by norm_num),?_⟩
  have hpq : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hW' : MemLp (fun x => |f x|) (ENNReal.ofReal (2:ℝ)) ν := by simpa using hW
  have hOne : MemLp (fun _ : X => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) ν := memLp_const _
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all ν (fun x => abs_nonneg (f x)))
    (ae_of_all ν (fun _ => zero_le_one)) hW' hOne
  simpa only [mul_one,Real.rpow_two,one_pow,integral_const,probReal_univ,one_smul,
    Real.one_rpow,Real.sqrt_eq_rpow,sq_abs] using hCS

theorem probability_event_square_bound (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) (f : X → ℝ) (hi : Integrable (fun x => f x^2) ν)
    (r : ℝ) (hr : 0 < r) (hgap : ∀ x ∈ S, r ≤ |f x|) :
    ν.real S ≤ (∫ x, f x^2 ∂ν)/r^2 := by
  have hI := (sampledIndicator_memLp ν S hS).integrable (by norm_num)
  have hMul : Integrable (fun x => r^2*sampledIndicator S x) ν := hI.const_mul _
  have hp (x : X) : r^2*sampledIndicator S x ≤ f x^2 := by
    by_cases hx : x ∈ S
    · rw [show sampledIndicator S x = 1 by simp [sampledIndicator,hx],mul_one]
      have he := hgap x hx
      nlinarith only [he,hr,abs_nonneg (f x),sq_abs (f x)]
    · rw [show sampledIndicator S x = 0 by simp [sampledIndicator,hx],mul_zero]
      exact sq_nonneg _
  have he := integral_mono hMul hi hp
  rw [integral_const_mul,sampledIndicator_mean ν S hS] at he
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith only [he])

theorem probability_event_two_squares_bound (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) (f g : X → ℝ)
    (hf : Integrable (fun x => f x^2) ν) (hg : Integrable (fun x => g x^2) ν)
    (r : ℝ) (hr : 0 < r) (hgap : ∀ x ∈ S, r ≤ max |f x| |g x|) :
    ν.real S ≤ ((∫ x, f x^2 ∂ν)+(∫ x, g x^2 ∂ν))/r^2 := by
  have hI := (sampledIndicator_memLp ν S hS).integrable (by norm_num)
  have hMul : Integrable (fun x => r^2*sampledIndicator S x) ν := hI.const_mul _
  have hSum : Integrable (fun x => f x^2+g x^2) ν := hf.add hg
  have hp (x : X) : r^2*sampledIndicator S x ≤ f x^2+g x^2 := by
    by_cases hx : x ∈ S
    · rw [show sampledIndicator S x = 1 by simp [sampledIndicator,hx],mul_one]
      rcases le_max_iff.mp (hgap x hx) with he|he
      · nlinarith only [he,hr,abs_nonneg (f x),sq_abs (f x),sq_nonneg (g x)]
      · nlinarith only [he,hr,abs_nonneg (g x),sq_abs (g x),sq_nonneg (f x)]
    · rw [show sampledIndicator S x = 0 by simp [sampledIndicator,hx],mul_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he := integral_mono hMul hSum hp
  have hSplit : (∫ x, f x^2+g x^2 ∂ν) = (∫ x, f x^2 ∂ν)+(∫ x, g x^2 ∂ν) := integral_add hf hg
  rw [integral_const_mul,sampledIndicator_mean ν S hS,hSplit] at he
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith only [he])

end Spatial.Analysis

end
end
