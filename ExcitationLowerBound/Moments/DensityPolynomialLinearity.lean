import ExcitationLowerBound.Center.Measure.EmpiricalCenterScoreMap
import ExcitationLowerBound.Moments.ProbabilityQuadraticBounds
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Fock.Sectors
import StrongCoupling.Spatial.Probability.DensityKernelProducts
import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels

/-!
# Density Polynomial Linearity
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {X : Type*} [MeasurableSpace X]

/-- The source mass variance uses the literal first and SECOND POWER moments.
The moment estimates are later supplied by the single original concentration
budget, rather than becoming new assumptions of the physical theorem. -/
theorem mass_variance_of_two_moments (ν : Measure X) [IsProbabilityMeasure ν]
    (M : X → ℝ) (hM : Measurable M) (D C δ : ℝ) (hD : 0 ≤ D)
    (hi1 : Integrable M ν) (hi2 : Integrable (fun x => M x^2) ν)
    (h1 : |(∫ x, M x ∂ν)-D| ≤ C*δ)
    (h2 : |(∫ x, M x^2 ∂ν)-D^2| ≤ C*δ) :
    MemLp M 2 ν ∧ MemLp (fun x => M x-D) 2 ν ∧
    Integrable (fun x => (M x-D)^2) ν ∧
    (∫ x, (M x-D)^2 ∂ν) ≤ C*(1+2*D)*δ := by
  have hMSq : Integrable (fun x => ‖M x‖^2) ν := by simpa only [Real.norm_eq_abs,sq_abs] using hi2
  have hMem : MemLp M 2 ν := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr hMSq
  have hCenter : MemLp (fun x => M x-D) 2 ν := hMem.sub (memLp_const _)
  have hCenterSq : Integrable (fun x => (M x-D)^2) ν := by
    have he := (memLp_two_iff_integrable_sq_norm hCenter.aestronglyMeasurable).mp hCenter
    simpa only [Real.norm_eq_abs,sq_abs] using he
  have hiSub : Integrable (fun x => M x^2-(2*D)*M x) ν := hi2.sub (hi1.const_mul _)
  have hExpand : (∫ x, (M x-D)^2 ∂ν) = (∫ x, M x^2 ∂ν)-2*D*(∫ x, M x ∂ν)+D^2 := by
    calc
      _ = ∫ x, (M x^2-(2*D)*M x)+D^2 ∂ν := integral_congr_ae (ae_of_all ν (fun x => by ring))
      _ = (∫ x, M x^2-(2*D)*M x ∂ν)+(∫ _x : X, D^2 ∂ν) := integral_add hiSub (integrable_const _)
      _ = _ := by
        have hs : (∫ x, M x^2-(2*D)*M x ∂ν) = (∫ x, M x^2 ∂ν)-(∫ x, (2*D)*M x ∂ν) :=
          integral_sub hi2 (hi1.const_mul _)
        rw [hs,integral_const_mul]
        simp only [integral_const,probReal_univ,one_smul]
  have hb1 := (abs_le.mp h1).1
  have hb2 := (abs_le.mp h2).2
  have hb1' := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 2*D by positivity)
  refine ⟨hMem,hCenter,hCenterSq,?_⟩
  nlinarith only [hExpand,hb1',hb2]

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

def InvariantMomentBudget (M : ℕ) (C α ε : ℝ) (u : ElectronPhononSpace) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → k ≤ M → ∀ (F : Coordinates k → ℝ) (hF : Measurable F),
    (∀ (Y : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => Y i+q) = F Y) →
    ∀ (A : ℝ), 0 ≤ A → (∀ z, |F z| ≤ A) →
    Integrable (fun c : JointConfiguration => densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2))
      (jointConfigurationMeasure u) ∧
    |(∫ c : JointConfiguration, densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)
        ∂jointConfigurationMeasure u)-
      (‖StrongCoupling.Pekar.centeredField‖^2)^k*densityPolynomialObservable F pekarProbabilityDensity| ≤
      C*A*max (Real.sqrt ε) (concentrationRate α)

/-- One original physical-state budget for every invariant polynomial test
AND the mass variance. All moment premises are discharged from physical energy,
normalization and the original hard cutoff; C precedes every state/kernel. -/
theorem unshiftedMassMomentBudget (B : HilbertBasis K ℂ OneBoson)
    (M : ℕ) (hM : 2 ≤ M) (C₀ : ℝ) (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      IsProbabilityMeasure (jointConfigurationMeasure u.val) ∧
      InvariantMomentBudget M C α ε u.val ∧
      MemLp (empiricalMass α) 2 (jointConfigurationMeasure u.val) ∧
      MemLp (fun c => empiricalMass α c-‖StrongCoupling.Pekar.centeredField‖^2) 2 (jointConfigurationMeasure u.val) ∧
      Integrable (fun c => (empiricalMass α c-‖StrongCoupling.Pekar.centeredField‖^2)^2) (jointConfigurationMeasure u.val) ∧
      (∫ c, (empiricalMass α c-‖StrongCoupling.Pekar.centeredField‖^2)^2 ∂jointConfigurationMeasure u.val) ≤
        C*(1+2*‖StrongCoupling.Pekar.centeredField‖^2)*max (Real.sqrt ε) (concentrationRate α) := by
  obtain ⟨C,hCp,hconc⟩ := invariantPolynomialConcentration B M (by omega) C₀ hC
  refine ⟨C,hCp,?_⟩
  intro α hα ε hε0 hε1 N hN u hunit hcut henergy
  have hstate := hconc α hα ε hε0 hε1 N hN u hunit hcut henergy
  let := hstate.1
  have hInv : InvariantMomentBudget M C α ε u.val := hstate.2
  have h1 := hInv 1 (by omega) (by omega) (fun _ : Coordinates 1 => (1:ℝ)) measurable_const
    (fun _ _ => rfl) 1 (by norm_num) (fun _ => by norm_num)
  have h2 := hInv 2 (by omega) (by omega) (fun _ : Coordinates 2 => (1:ℝ)) measurable_const
    (fun _ _ => rfl) 1 (by norm_num) (fun _ => by norm_num)
  have hm1 : Integrable (fun c : JointConfiguration => empiricalMass α c) (jointConfigurationMeasure u.val) ∧
      |(∫ c, empiricalMass α c ∂jointConfigurationMeasure u.val)-‖StrongCoupling.Pekar.centeredField‖^2| ≤
        C*max (Real.sqrt ε) (concentrationRate α) := by
    simpa only [empiricalMass,densityPolynomialObservable_empirical_one,pow_one,
      densityPolynomialObservable_one,probReal_univ,one_pow,mul_one] using h1
  have hm2 : Integrable (fun c => (empiricalMass α c)^2) (jointConfigurationMeasure u.val) ∧
      |(∫ c, (empiricalMass α c)^2 ∂jointConfigurationMeasure u.val)-(‖StrongCoupling.Pekar.centeredField‖^2)^2| ≤
        C*max (Real.sqrt ε) (concentrationRate α) := by
    simpa only [empiricalMass,densityPolynomialObservable_empirical_one,
      densityPolynomialObservable_one,probReal_univ,one_pow,mul_one] using h2
  have hv := mass_variance_of_two_moments (jointConfigurationMeasure u.val) (empiricalMass α)
    (empiricalMass_measurable α) (‖StrongCoupling.Pekar.centeredField‖^2) C
    (max (Real.sqrt ε) (concentrationRate α)) (sq_nonneg _) hm1.1 hm2.1 hm1.2 hm2.2
  exact ⟨hstate.1,hInv,hv⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons

def unshiftedGoodMassEvent (α : ℝ) : Set JointConfiguration :=
  {c | ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ empiricalMass α c}

theorem unshiftedGoodMassEvent_measurable (α : ℝ) : MeasurableSet (unshiftedGoodMassEvent α) :=
  (empiricalMass_measurable α) measurableSet_Ici

theorem good_mass_count_pos (α : ℝ) (n : ℕ)
    (hn : ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ (n:ℝ)*(α^2)⁻¹) : 1 ≤ n := by
  by_contra hz
  have he : n=0 := by omega
  rw [he,Nat.cast_zero,zero_mul] at hn
  have hp := pekarChosenField_mass_pos
  linarith only [hn,hp]

/-- Empirical probability on A, fixed original
Pekar probability on A-complement. No division by zero or bad-event
factorization is assumed. -/
def normalizedJointEmpiricalMeasure (α : ℝ) (c : JointConfiguration) : Measure Spatial.EuclideanSpace3 :=
  if c ∈ unshiftedGoodMassEvent α then normalizedEmpiricalMeasure c.2 else pekarProbabilityDensity

theorem normalizedJointEmpiricalMeasure_isProbability (α : ℝ) (c : JointConfiguration) :
    IsProbabilityMeasure (normalizedJointEmpiricalMeasure α c) := by
  unfold normalizedJointEmpiricalMeasure
  split_ifs with hc
  · exact normalizedEmpiricalMeasure_isProbability (good_mass_count_pos α c.1 hc) c.2
  · infer_instance

def empiricalMassNN (α : ℝ) (c : JointConfiguration) : ℝ≥0 :=
  (c.1:ℝ≥0)*Real.toNNReal ((α^2)⁻¹)

theorem empiricalMassNN_coe (α : ℝ) (c : JointConfiguration) :
    (empiricalMassNN α c:ℝ) = empiricalMass α c := by
  simp only [empiricalMassNN,empiricalMass,NNReal.coe_mul,NNReal.coe_natCast,
    Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α))]

theorem empiricalMeasure_factorization_on_good (α : ℝ) (c : JointConfiguration)
    (hc : c ∈ unshiftedGoodMassEvent α) :
    scaledEmpiricalConfigurationMeasure α c.2 = empiricalMassNN α c • normalizedJointEmpiricalMeasure α c := by
  rw [normalizedJointEmpiricalMeasure,ite_eq_left hc]
  exact empiricalConfigurationMeasure_eq_mass_smul_normalized (good_mass_count_pos α c.1 hc)
    (Real.toNNReal ((α^2)⁻¹)) c.2

def normalizedJointDensityPolynomial {k : ℕ} (F : Coordinates k → ℝ) (α : ℝ)
    (c : JointConfiguration) : ℝ := densityPolynomialObservable F (normalizedJointEmpiricalMeasure α c)

theorem densityPolynomialObservable_normalized_empirical {k n : ℕ} (F : Coordinates k → ℝ) (Y : Coordinates n) :
    densityPolynomialObservable F (normalizedEmpiricalMeasure Y) = (n:ℝ)⁻¹^k*empiricalTupleSum F Y := by
  unfold densityPolynomialObservable normalizedEmpiricalMeasure
  rw [integral_pi_empiricalConfigurationMeasure]
  simp only [NNReal.coe_inv,NNReal.coe_natCast]

theorem normalizedJointDensityPolynomial_measurable {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (α : ℝ) : Measurable (normalizedJointDensityPolynomial F α) := by
  apply jointConfiguration_measurable
  intro n
  by_cases hn : ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ (n:ℝ)*(α^2)⁻¹
  · change Measurable (fun Y : Coordinates n => densityPolynomialObservable F
      (if ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ (n:ℝ)*(α^2)⁻¹ then normalizedEmpiricalMeasure Y else pekarProbabilityDensity))
    simp only [ite_eq_left hn]
    have he : (fun Y : Coordinates n => densityPolynomialObservable F (normalizedEmpiricalMeasure Y)) =
        (fun Y => (n:ℝ)⁻¹^k*empiricalTupleSum F Y) := funext (fun Y => densityPolynomialObservable_normalized_empirical F Y)
    rw [he]
    exact measurable_const.mul (measurable_empiricalTupleSum F hF)
  · change Measurable (fun Y : Coordinates n => densityPolynomialObservable F
      (if ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ (n:ℝ)*(α^2)⁻¹ then normalizedEmpiricalMeasure Y else pekarProbabilityDensity))
    simp only [ite_eq_right hn]
    exact measurable_const

theorem normalizedJointDensityPolynomial_bad {k : ℕ} (F : Coordinates k → ℝ) (α : ℝ)
    (c : JointConfiguration) (hc : c ∉ unshiftedGoodMassEvent α) :
    normalizedJointDensityPolynomial F α c = densityPolynomialObservable F pekarProbabilityDensity := by
  rw [normalizedJointDensityPolynomial,normalizedJointEmpiricalMeasure,ite_eq_right hc]

theorem normalizedJointDensityPolynomial_good {k : ℕ} (F : Coordinates k → ℝ) (α : ℝ)
    (c : JointConfiguration) (hc : c ∈ unshiftedGoodMassEvent α) :
    normalizedJointDensityPolynomial F α c = (empiricalMass α c)⁻¹^k*
      densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2) := by
  let := normalizedJointEmpiricalMeasure_isProbability α c
  have hMp : 0 < empiricalMass α c := (by have hD := pekarChosenField_mass_pos; change ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ empiricalMass α c at hc; linarith only [hD,hc])
  have he : densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2) =
      (empiricalMass α c)^k*normalizedJointDensityPolynomial F α c := by
    have hraw := congrArg (densityPolynomialObservable F) (empiricalMeasure_factorization_on_good α c hc)
    have hsc := densityPolynomialObservable_smul F (empiricalMassNN α c) (normalizedJointEmpiricalMeasure α c)
    simpa only [empiricalMassNN_coe,normalizedJointDensityPolynomial] using hraw.trans hsc
  rw [he,inv_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero k hMp.ne'),one_mul]

def normalizedJointOrbitDistance (α : ℝ) (c : JointConfiguration) : ℝ :=
  boundedLipschitzOrbitDistance pekarProbabilityDensity (normalizedJointEmpiricalMeasure α c)

theorem normalizedJointOrbitDistance_measurable (α : ℝ) : Measurable (normalizedJointOrbitDistance α) := by
  apply jointConfiguration_measurable
  intro n
  by_cases hn : ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ (n:ℝ)*(α^2)⁻¹
  · change Measurable (fun Y : Coordinates n => boundedLipschitzOrbitDistance pekarProbabilityDensity
      (if ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ (n:ℝ)*(α^2)⁻¹ then normalizedEmpiricalMeasure Y else pekarProbabilityDensity))
    simp only [ite_eq_left hn]
    exact (boundedLipschitzOrbitDistance_empirical_lipschitz (good_mass_count_pos α n hn) pekarProbabilityDensity).continuous.measurable
  · change Measurable (fun Y : Coordinates n => boundedLipschitzOrbitDistance pekarProbabilityDensity
      (if ‖StrongCoupling.Pekar.centeredField‖^2/2 ≤ (n:ℝ)*(α^2)⁻¹ then normalizedEmpiricalMeasure Y else pekarProbabilityDensity))
    simp only [ite_eq_right hn]
    exact measurable_const

theorem normalizedJointDensityPolynomial_square {k : ℕ} (F : Coordinates k → ℝ) (α : ℝ)
    (c : JointConfiguration) :
    normalizedJointDensityPolynomial (densityKernelProduct F F) α c = (normalizedJointDensityPolynomial F α c)^2 := by
  let := normalizedJointEmpiricalMeasure_isProbability α c
  exact densityPolynomialObservable_square F _

theorem empiricalOrbitDistance_good_bound (α : ℝ) (c : JointConfiguration)
    (hc : c ∈ unshiftedGoodMassEvent α) :
    empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c ≤
      |empiricalMass α c-‖StrongCoupling.Pekar.centeredField‖^2|+‖StrongCoupling.Pekar.centeredField‖^2*normalizedJointOrbitDistance α c := by
  let := normalizedJointEmpiricalMeasure_isProbability α c
  have hD : 0 < ((‖StrongCoupling.Pekar.centeredField‖₊^2:ℝ≥0):ℝ) := by simpa only [NNReal.coe_pow,coe_nnNorm] using pekarChosenField_mass_pos
  have he := boundedLipschitzOrbitDistance_mass_change pekarProbabilityDensity (normalizedJointEmpiricalMeasure α c)
    (empiricalMassNN α c) (‖StrongCoupling.Pekar.centeredField‖₊^2) hD
  change boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (scaledEmpiricalConfigurationMeasure α c.2) ≤ _
  rw [pekarDensityMeasure_eq_mass_smul_probability,empiricalMeasure_factorization_on_good α c hc]
  simpa only [empiricalMassNN_coe,NNReal.coe_pow,coe_nnNorm,normalizedJointOrbitDistance] using he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis
open Spatial.Bosons

theorem densityPolynomialObservable_abs_le_mass {k : ℕ} (F : Coordinates k → ℝ) (A : ℝ)
    (hb : ∀ Y, |F Y| ≤ A) (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    |densityPolynomialObservable F ν| ≤ A*(ν.real univ)^k := by
  have hPi : (Measure.pi (fun _ : Fin k => ν)).real univ = (ν.real univ)^k := by
    simpa only [densityPolynomialObservable,integral_const,smul_eq_mul,mul_one] using
      densityPolynomialObservable_one k ν
  have he := norm_integral_le_of_norm_le_const (μ := Measure.pi (fun _ : Fin k => ν)) (f := F) (C := A)
    (ae_of_all _ (fun Y => by simpa only [Real.norm_eq_abs] using hb Y))
  simpa only [Real.norm_eq_abs,hPi,densityPolynomialObservable] using he

theorem densityPolynomialObservable_unit_bounds {k : ℕ} (F : Coordinates k → ℝ)
    (hb : ∀ Y, 0 ≤ F Y ∧ F Y ≤ 1) (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν] :
    0 ≤ densityPolynomialObservable F ν ∧ densityPolynomialObservable F ν ≤ 1 := by
  have ha : ∀ Y, |F Y| ≤ 1 := fun Y => by rw [abs_of_nonneg (hb Y).1]; exact (hb Y).2
  have he := densityPolynomialObservable_abs_le_mass F 1 ha ν
  simp only [probReal_univ,one_pow,mul_one] at he
  exact ⟨integral_nonneg (fun Y => (hb Y).1),(le_abs_self _).trans he⟩

theorem normalizedJointDensityPolynomial_abs_le {k : ℕ} (F : Coordinates k → ℝ) (A : ℝ)
    (hb : ∀ Y, |F Y| ≤ A) (α : ℝ) (c : JointConfiguration) :
    |normalizedJointDensityPolynomial F α c| ≤ A := by
  let := normalizedJointEmpiricalMeasure_isProbability α c
  have he := densityPolynomialObservable_abs_le_mass F A hb (normalizedJointEmpiricalMeasure α c)
  simpa only [normalizedJointDensityPolynomial,probReal_univ,one_pow,mul_one] using he

theorem normalizedJointDensityPolynomial_unit_bounds {k : ℕ} (F : Coordinates k → ℝ)
    (hb : ∀ Y, 0 ≤ F Y ∧ F Y ≤ 1) (α : ℝ) (c : JointConfiguration) :
    0 ≤ normalizedJointDensityPolynomial F α c ∧ normalizedJointDensityPolynomial F α c ≤ 1 := by
  let := normalizedJointEmpiricalMeasure_isProbability α c
  simpa only [normalizedJointDensityPolynomial] using
    densityPolynomialObservable_unit_bounds F hb (normalizedJointEmpiricalMeasure α c)

theorem normalizedJointDensityPolynomial_integrable {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (A : ℝ) (hb : ∀ Y, |F Y| ≤ A) (α : ℝ) (u : ElectronPhononSpace) :
    Integrable (normalizedJointDensityPolynomial F α) (jointConfigurationMeasure u) :=
  jointConfigurationMeasure_integrable u _ (normalizedJointDensityPolynomial_measurable F hF α) A
    (normalizedJointDensityPolynomial_abs_le F A hb α)

theorem empiricalPolynomial_measurable {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (α : ℝ) :
    Measurable (fun c : JointConfiguration => densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)) :=
  jointConfiguration_measurable _ (fun _ => measurable_densityPolynomialObservable_empirical α F hF)

theorem empiricalPolynomial_bound_ae {k : ℕ} (F : Coordinates k → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ Y, |F Y| ≤ A)
    (u : ElectronPhononSpace) (N : ℕ) (hcut : (cutoff Sector N).compLp u = u)
    (α C₀ : ℝ) (hα : 0 < α) (hN : (N:ℝ) ≤ C₀*α^2) :
    ∀ᵐ c ∂jointConfigurationMeasure u,
      |densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)| ≤ A*C₀^k := by
  filter_upwards [empiricalMass_cutoff_bound u N hcut α C₀ hα hN] with c hc
  let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α c.2) := by
    unfold scaledEmpiricalConfigurationMeasure
    infer_instance
  have he := densityPolynomialObservable_abs_le_mass F A hb (scaledEmpiricalConfigurationMeasure α c.2)
  have he' : |densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)| ≤ A*(empiricalMass α c)^k := by
    simpa only [scaledEmpiricalConfigurationMeasure_mass,empiricalMass] using he
  exact he'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (empiricalMass_nonneg α c) hc k) hA)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

/-- Literal product kernel, including every repeated empirical index. -/
def densityProductKernel {k : ℕ} (f : Fin k → Spatial.EuclideanSpace3 → ℝ)
    (Y : Spatial.Bosons.Coordinates k) : ℝ := ∏ i, f i (Y i)

theorem densityProductKernel_measurable {k : ℕ} (f : Fin k → Spatial.EuclideanSpace3 → ℝ)
    (hf : ∀ i, Measurable (f i)) : Measurable (densityProductKernel f) := by
  unfold densityProductKernel
  fun_prop

theorem densityProductKernel_bound {k : ℕ} (f : Fin k → Spatial.EuclideanSpace3 → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hf : ∀ i y, |f i y| ≤ A) (Y : Spatial.Bosons.Coordinates k) :
    |densityProductKernel f Y| ≤ A ^ k := by
  unfold densityProductKernel
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _i : Fin k, A := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => hf i (Y i))
    _ = _ := by simp

/-- Exact product-integral identity for the original density polynomial. -/
theorem densityPolynomialObservable_product {k : ℕ}
    (f : Fin k → Spatial.EuclideanSpace3 → ℝ)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable (densityProductKernel f) ν = ∏ i, ∫ y, f i y ∂ν := by
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin k => ν) f

/-- Literal powers of a one-point observable are degree-k product kernels. -/
def densityPowerKernel (k : ℕ) (f : Spatial.EuclideanSpace3 → ℝ) : Spatial.Bosons.Coordinates k → ℝ :=
  densityProductKernel (fun _ => f)

theorem densityPolynomialObservable_power (k : ℕ) (f : Spatial.EuclideanSpace3 → ℝ)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable (densityPowerKernel k f) ν = (∫ y, f y ∂ν) ^ k := by
  rw [densityPowerKernel, densityPolynomialObservable_product]
  simp

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem densityPolynomial_kernel_integrable {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (A : ℝ) (hbound : ∀ Y, |F Y| ≤ A)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    Integrable F (Measure.pi (fun _ : Fin k => ν)) := by
  apply Integrable.of_bound hF.aestronglyMeasurable A
  exact Filter.Eventually.of_forall (fun Y => by simpa only [Real.norm_eq_abs] using hbound Y)

theorem densityPolynomialObservable_const_mul {k : ℕ} (c : ℝ) (F : Coordinates k → ℝ)
    (ν : Measure Spatial.EuclideanSpace3) :
    densityPolynomialObservable (fun Y => c * F Y) ν = c * densityPolynomialObservable F ν :=
  integral_const_mul c F

theorem densityPolynomialObservable_add {k : ℕ} (F G : Coordinates k → ℝ)
    (hF : Measurable F) (hG : Measurable G) (A B : ℝ)
    (hbF : ∀ Y, |F Y| ≤ A) (hbG : ∀ Y, |G Y| ≤ B)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable (fun Y => F Y + G Y) ν =
      densityPolynomialObservable F ν + densityPolynomialObservable G ν :=
  integral_add (densityPolynomial_kernel_integrable F hF A hbF ν)
    (densityPolynomial_kernel_integrable G hG B hbG ν)

theorem densityPolynomialObservable_finset_sum {k : ℕ} {J : Type*} (s : Finset J)
    (F : J → Coordinates k → ℝ) (hF : ∀ j ∈ s, Measurable (F j)) (A : J → ℝ)
    (hb : ∀ j ∈ s, ∀ Y, |F j Y| ≤ A j)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable (fun Y => ∑ j ∈ s, F j Y) ν =
      ∑ j ∈ s, densityPolynomialObservable (F j) ν :=
  integral_finsetSum s (fun j hj => densityPolynomial_kernel_integrable (F j) (hF j hj) (A j) (hb j hj) ν)

end Spatial.Analysis

end
end
