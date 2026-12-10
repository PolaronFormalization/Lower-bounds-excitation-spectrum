module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Restriction to sets of finite measure

Hölder estimates for lowering the Lᵖ exponent after restricting a function to a set
of finite measure.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The Hölder constant for the finite-measure inclusion from `Lᵖ` into `L¹`. -/
def toL1OfFiniteMeasureBound : ℝ :=
  ((μ univ) ^ (1 - 1 / p.toReal)).toReal

omit [IsFiniteMeasure μ] [Fact (1 ≤ p)] in
lemma toL1OfFiniteMeasureBound_nonneg : 0 ≤ toL1OfFiniteMeasureBound μ p :=
  ENNReal.toReal_nonneg

lemma toL1OfFiniteMeasure_exponent_nonneg (hp : p ≠ ⊤) : 0 ≤ 1 - 1 / p.toReal := by
  have hreal : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
  exact sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hreal)).mpr hreal)

lemma toL1OfFiniteMeasure_factor_ne_top (hp : p ≠ ⊤) :
    (μ univ) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (toL1OfFiniteMeasure_exponent_nonneg p hp)
    (measure_ne_top μ univ)

/-- The inclusion of almost-everywhere classes, before adding its norm bound. -/
def toL1OfFiniteMeasureₗ : Lp ℂ p μ →ₗ[ℂ] Lp ℂ 1 μ where
  toFun f := ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent
      (Fact.out : (1 : ℝ≥0∞) ≤ p)), Lp.coeFn_add f g,
      Lp.coeFn_add
        (((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp f)
        (((Lp.memLp g).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp g),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)),
      MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p))]
      with x hleft hadd hright hf hg
    exact hleft.trans (hadd.trans (by simpa only [Pi.add_apply, hf, hg] using hright.symm))
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent
      (Fact.out : (1 : ℝ≥0∞) ≤ p)), Lp.coeFn_smul c f,
      Lp.coeFn_smul c (((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp f),
      MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p))]
      with x hleft hsmul hright hf
    exact hleft.trans (hsmul.trans (by simpa only [Pi.smul_apply, RingHom.id_apply, hf] using hright.symm))

lemma toL1OfFiniteMeasureₗ_ae (f : Lp ℂ p μ) :
    toL1OfFiniteMeasureₗ μ p f =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p))

lemma toL1OfFiniteMeasureₗ_norm_le (hp : p ≠ ⊤) (f : Lp ℂ p μ) :
    ‖toL1OfFiniteMeasureₗ μ p f‖ ≤ toL1OfFiniteMeasureBound μ p * ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (Fact.out : (1 : ℝ≥0∞) ≤ p) (Lp.memLp f).aestronglyMeasurable
  have hfactor := toL1OfFiniteMeasure_factor_ne_top μ p hp
  have hrhs : eLpNorm f p μ * (μ univ) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top hfactor
  have hreal := ENNReal.toReal_mono hrhs (by simpa using h)
  rw [Lp.norm_def, eLpNorm_congr_ae (toL1OfFiniteMeasureₗ_ae μ p f)]
  simpa only [toL1OfFiniteMeasureBound, Lp.norm_def, ENNReal.toReal_mul, mul_comm]
    using hreal

/-- The finite-measure Hölder inclusion as a complex continuous linear map. -/
def toL1OfFiniteMeasure (hp : p ≠ ⊤) : Lp ℂ p μ →L[ℂ] Lp ℂ 1 μ :=
  (toL1OfFiniteMeasureₗ μ p).mkContinuous (toL1OfFiniteMeasureBound μ p)
    (toL1OfFiniteMeasureₗ_norm_le μ p hp)

lemma toL1OfFiniteMeasure_ae (hp : p ≠ ⊤) (f : Lp ℂ p μ) :
    toL1OfFiniteMeasure μ p hp f =ᵐ[μ] f :=
  toL1OfFiniteMeasureₗ_ae μ p f

lemma toL1OfFiniteMeasure_norm_le (hp : p ≠ ⊤) (f : Lp ℂ p μ) :
    ‖toL1OfFiniteMeasure μ p hp f‖ ≤ toL1OfFiniteMeasureBound μ p * ‖f‖ :=
  toL1OfFiniteMeasureₗ_norm_le μ p hp f

lemma toL1OfFiniteMeasure_opNorm_le (hp : p ≠ ⊤) :
    ‖toL1OfFiniteMeasure μ p hp‖ ≤ toL1OfFiniteMeasureBound μ p :=
  LinearMap.mkContinuous_norm_le _ (toL1OfFiniteMeasureBound_nonneg μ p) _

/-- Passing through the inclusion preserves all almost-everywhere equalities. -/
lemma toL1OfFiniteMeasure_injective (hp : p ≠ ⊤) :
    Function.Injective (toL1OfFiniteMeasure μ p hp) := by
  intro f g h
  apply Lp.ext
  exact (toL1OfFiniteMeasure_ae μ p hp f).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 1 μ => (u : α → ℂ)) h)).trans
      (toL1OfFiniteMeasure_ae μ p hp g))

end MeasureTheory.Lp

open MeasureTheory
open scoped ENNReal
namespace MeasureTheory.Lp
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (s : Set α)
    [IsFiniteMeasure (μ.restrict s)]

/-- Restriction to a finite-measure set, followed by the Hölder inclusion. -/
def restrictToL1OfFiniteMeasure : Lp ℂ p μ →L[ℂ] Lp ℂ 1 (μ.restrict s) :=
  (toL1OfFiniteMeasure (μ.restrict s) p hp).comp
    (LpToLpRestrictCLM α ℂ ℂ μ p s)

lemma restrictToL1OfFiniteMeasure_ae (f : Lp ℂ p μ) :
    restrictToL1OfFiniteMeasure μ p hp s f =ᵐ[μ.restrict s] f :=
  (toL1OfFiniteMeasure_ae (μ.restrict s) p hp _).trans
    (LpToLpRestrictCLM_coeFn ℂ s f)

include hp in
lemma integrableOn_of_finiteMeasureRestriction (f : Lp ℂ p μ) : IntegrableOn f s μ :=
  (L1.integrable_coeFn (restrictToL1OfFiniteMeasure μ p hp s f)).congr
    (restrictToL1OfFiniteMeasure_ae μ p hp s f)

lemma integral_norm_le_restrictToL1_bound (f : Lp ℂ p μ) :
    (∫ x in s, ‖f x‖ ∂μ) ≤ ‖restrictToL1OfFiniteMeasure μ p hp s‖ * ‖f‖ := by
  calc
    (∫ x in s, ‖f x‖ ∂μ) = ‖restrictToL1OfFiniteMeasure μ p hp s f‖ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae ((restrictToL1OfFiniteMeasure_ae μ p hp s f).fun_comp norm).symm
    _ ≤ _ := (restrictToL1OfFiniteMeasure μ p hp s).le_opNorm f

/-- The set integral as a bounded functional on the `Lᵖ` space. -/
def setIntegralOfFiniteMeasure : Lp ℂ p μ →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (restrictToL1OfFiniteMeasure μ p hp s)

lemma setIntegralOfFiniteMeasure_apply (f : Lp ℂ p μ) :
    setIntegralOfFiniteMeasure μ p hp s f = ∫ x in s, f x ∂μ := by
  change L1.integralCLM' ℂ (restrictToL1OfFiniteMeasure μ p hp s f) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (restrictToL1OfFiniteMeasure_ae μ p hp s f)

end MeasureTheory.Lp
