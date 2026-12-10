import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.ProductTensors
import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels
import StrongCoupling.Spatial.Probability.EmpiricalDistanceContinuity

/-!
# Finite Bounded Lipschitz Distance
-/

section

/-! Polynomial density observables on the original one-phonon L² space.
The actual density product is identified with the density of the original
product tensor before any operator bound is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

private theorem withDensity_norm_sq_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : Lp ℂ 2 μ) (s : Set X) (hs : MeasurableSet s) :
    μ.withDensity (fun x => ENNReal.ofReal (‖u x‖^2)) s =
      ENNReal.ofReal (∫ x in s, ‖u x‖^2 ∂μ) := by
  rw [withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal
    (((Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)).restrict)
    (Eventually.of_forall (fun x => sq_nonneg ‖u x‖))).symm

def fieldDensityMeasure (f : Spatial.OnePhonon) : Measure Spatial.EuclideanSpace3 :=
  volume.withDensity (fun x => ENNReal.ofReal (‖f x‖^2))

instance instIsFiniteMeasureFieldDensityMeasure (f : Spatial.OnePhonon) :
    IsFiniteMeasure (fieldDensityMeasure f) := by
  constructor
  rw [fieldDensityMeasure,withDensity_norm_sq_apply volume f Set.univ MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

/-- Exact density of the original product tensor: no substitute probability
space or unproved product-density identity is assumed. -/
theorem pi_fieldDensityMeasure (k : ℕ) (f : Spatial.OnePhonon) :
    Measure.pi (fun _ : Fin k => fieldDensityMeasure f) =
      (sectorMeasure k).withDensity
        (fun x => ENNReal.ofReal (‖rawTensor k (fun _ => f) x‖^2)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_norm_sq_apply (sectorMeasure k) _ (Set.pi Set.univ s)
    (MeasurableSet.univ_pi hs)]
  simp_rw [fieldDensityMeasure,withDensity_norm_sq_apply volume f _ (hs _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (fun x => sq_nonneg ‖f x‖))]
  congr 1
  have he : (fun x : Coordinates k => ‖rawTensor k (fun _ => f) x‖^2) =ᵐ[sectorMeasure k]
      (fun x => ∏ j : Fin k, ‖f (x j)‖^2) := by
    filter_upwards [rawTensor_ae k (fun _ => f)] with x hx
    rw [hx]
    simp only [rawTensorRep,norm_prod,Finset.prod_pow]
  rw [integral_congr_ae (ae_restrict_of_ae he),sectorMeasure,Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod
    (μ := fun j : Fin k => (volume : Measure Spatial.EuclideanSpace3).restrict (s j))
    (fun _ x => ‖f x‖^2)

def densityKernelMultiplier {k : ℕ} (F : Coordinates k → ℝ) (hF : Measurable F)
    {A : ℝ} (hbound : ∀ x, |F x| ≤ A) : AmbientSector k →L[ℂ] AmbientSector k :=
  boundedMultiplier (fun x => (F x:ℂ)) (Complex.continuous_ofReal.measurable.comp hF)
    (Eventually.of_forall (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hbound x))

def fieldDensityPolynomial {k : ℕ} (F : Coordinates k → ℝ) (f : Spatial.OnePhonon) : ℝ :=
  densityPolynomialObservable F (fieldDensityMeasure f)

/-- The actual product-density observable equals its original tensor quadratic
pairing. This identifies the concrete object before applying operator bounds. -/
theorem fieldDensityPolynomial_eq_pairing {k : ℕ} (F : Coordinates k → ℝ) (hF : Measurable F)
    {A : ℝ} (hbound : ∀ x, |F x| ≤ A) (f : Spatial.OnePhonon) :
    fieldDensityPolynomial F f =
      (⟪rawTensor k (fun _ => f),densityKernelMultiplier F hF hbound (rawTensor k (fun _ => f))⟫_ℂ).re := by
  let v := rawTensor k (fun _ => f)
  let M := densityKernelMultiplier F hF hbound
  have hρ : Measurable (fun x : Coordinates k => ENNReal.ofReal (‖v x‖^2)) :=
    ((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal
  rw [fieldDensityPolynomial,densityPolynomialObservable,pi_fieldDensityMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul hρ
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  have hi := L2.integrable_inner (𝕜 := ℂ) v (M v)
  have hr : (∫ x : Coordinates k, (⟪v x,M v x⟫_ℂ).re ∂sectorMeasure k) =
      (∫ x : Coordinates k, ⟪v x,M v x⟫_ℂ ∂sectorMeasure k).re := integral_re hi
  rw [L2.inner_def,← hr]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_ae (fun x : Coordinates k => (F x:ℂ))
    (Complex.continuous_ofReal.measurable.comp hF)
    (Eventually.of_forall (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hbound x)) v] with x hx
  change (F x:ℂ) • v x = M v x at hx
  rw [← hx,inner_smul_right]
  change (‖v x‖^2:ℝ)*F x = RCLike.re ((F x:ℂ)*⟪v x,v x⟫_ℂ)
  calc
    _ = F x*(‖v x‖^2:ℝ) := mul_comm _ _
    _ = F x*RCLike.re ⟪v x,v x⟫_ℂ :=
      congrArg (fun r : ℝ => F x*r) (norm_sq_eq_re_inner (𝕜 := ℂ) (v x))
    _ = _ := (RCLike.re_ofReal_mul (K := ℂ) (F x) ⟪v x,v x⟫_ℂ).symm

theorem continuous_fieldDensityPolynomial {k : ℕ} (F : Coordinates k → ℝ) (hF : Measurable F)
    {A : ℝ} (hbound : ∀ x, |F x| ≤ A) : Continuous (fieldDensityPolynomial F) := by
  have hT : Continuous (fun f : Spatial.OnePhonon => rawTensor k (fun _ => f)) :=
    (rawTensorContinuous k).cont.comp (continuous_pi (fun _ => continuous_id))
  have hq := Complex.continuous_re.comp (hT.inner (𝕜 := ℂ)
    ((densityKernelMultiplier F hF hbound).continuous.comp hT))
  exact hq.congr (fun f => (fieldDensityPolynomial_eq_pairing F hF hbound f).symm)

private theorem quadratic_operator_sub_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (M : E →L[ℂ] E) (u v : E) :
    |(⟪u,M u⟫_ℂ).re-(⟪v,M v⟫_ℂ).re| ≤ ‖M‖*(‖u‖+‖v‖)*‖u-v‖ := by
  have he : ⟪u,M u⟫_ℂ-⟪v,M v⟫_ℂ = ⟪u-v,M u⟫_ℂ+⟪v,M (u-v)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    ring
  calc
    _ = |(⟪u,M u⟫_ℂ-⟪v,M v⟫_ℂ).re| := by rw [Complex.sub_re]
    _ ≤ ‖⟪u,M u⟫_ℂ-⟪v,M v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ = ‖⟪u-v,M u⟫_ℂ+⟪v,M (u-v)⟫_ℂ‖ := congrArg norm he
    _ ≤ ‖⟪u-v,M u⟫_ℂ‖+‖⟪v,M (u-v)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u-v‖*‖M u‖+‖v‖*‖M (u-v)‖ :=
      add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _)
    _ ≤ ‖u-v‖*(‖M‖*‖u‖)+‖v‖*(‖M‖*‖u-v‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (M.le_opNorm u) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (M.le_opNorm (u-v)) (norm_nonneg _))
    _ = _ := by ring

/-- Direct reuse of the original continuous multilinear product tensor. -/
theorem rawTensor_power_sub_norm_le (k : ℕ) (hk : 0 < k) (f g : Spatial.OnePhonon) :
    ‖rawTensor k (fun _ => f)-rawTensor k (fun _ => g)‖ ≤
      (k:ℝ)*(max ‖f‖ ‖g‖)^(k-1)*‖f-g‖ := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h := (rawTensorContinuous k).norm_image_sub_le (fun _ => f) (fun _ => g)
  have he : ((fun _ : Fin k => f)-(fun _ : Fin k => g)) = (fun _ : Fin k => f-g) := rfl
  rw [he] at h
  simp only [pi_norm_const,Fintype.card_fin] at h
  calc
    _ ≤ ‖rawTensorContinuous k‖*(k:ℝ)*max ‖f‖ ‖g‖^(k-1)*‖f-g‖ := h
    _ ≤ 1*(k:ℝ)*max ‖f‖ ‖g‖^(k-1)*‖f-g‖ := by
      gcongr
      exact rawTensorContinuous_norm k
    _ = _ := by ring

theorem densityKernelMultiplier_opNorm_le {k : ℕ} (F : Coordinates k → ℝ) (hF : Measurable F)
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A) :
    ‖densityKernelMultiplier F hF hbound‖ ≤ A :=
  boundedMultiplier_opNorm_le (fun x => (F x:ℂ))
    (Complex.continuous_ofReal.measurable.comp hF) hA _

theorem fieldDensityPolynomial_abs_le {k : ℕ} (F : Coordinates k → ℝ) (hF : Measurable F)
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A) (f : Spatial.OnePhonon) :
    |fieldDensityPolynomial F f| ≤ A*‖f‖^(2*k) := by
  let v := rawTensor k (fun _ => f)
  let M := densityKernelMultiplier F hF hbound
  have hM : ‖M v‖ ≤ A*‖v‖ := (M.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (densityKernelMultiplier_opNorm_le F hF hA hbound) (norm_nonneg v))
  calc
    _ = |(⟪v,M v⟫_ℂ).re| := congrArg abs (fieldDensityPolynomial_eq_pairing F hF hbound f)
    _ ≤ ‖⟪v,M v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖*‖M v‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖v‖*(A*‖v‖) := mul_le_mul_of_nonneg_left hM (norm_nonneg v)
    _ = _ := by
      dsimp only [v]
      rw [rawTensor_norm,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [show 2*k = k+k by omega,pow_add]
      ring

private theorem polynomial_tensor_scalar_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : ℕ) (hk : 0 < k) :
    (a^k+b^k)*(max a b)^(k-1) ≤ (a+b)^(2*k-1) := by
  have hp := pow_add_pow_le ha hb (Nat.ne_of_gt hk)
  have hm : max a b ≤ a+b := max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
  have hmax : 0 ≤ max a b := ha.trans (le_max_left _ _)
  calc
    _ ≤ (a+b)^k*(a+b)^(k-1) := mul_le_mul hp (pow_le_pow_left₀ hmax hm _)
      (pow_nonneg hmax _) (pow_nonneg (add_nonneg ha hb) _)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The pointwise polynomial-density estimate, obtained from the
same product-density observable and original native tensor telescoping. -/
theorem fieldDensityPolynomial_sub_le {k : ℕ} (hk : 0 < k)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, |F x| ≤ A) (f g : Spatial.OnePhonon) :
    |fieldDensityPolynomial F f-fieldDensityPolynomial F g| ≤
      (k:ℝ)*A*(‖f‖+‖g‖)^(2*k-1)*‖f-g‖ := by
  let M := densityKernelMultiplier F hF hbound
  have hM := densityKernelMultiplier_opNorm_le F hF hA hbound
  have ht := rawTensor_power_sub_norm_le k hk f g
  have hp := polynomial_tensor_scalar_bound ‖f‖ ‖g‖ (norm_nonneg _) (norm_nonneg _) k hk
  calc
    _ = |(⟪rawTensor k (fun _ => f),M (rawTensor k (fun _ => f))⟫_ℂ).re-
        (⟪rawTensor k (fun _ => g),M (rawTensor k (fun _ => g))⟫_ℂ).re| := by
      rw [fieldDensityPolynomial_eq_pairing F hF hbound f,fieldDensityPolynomial_eq_pairing F hF hbound g]
    _ ≤ ‖M‖*(‖rawTensor k (fun _ => f)‖+‖rawTensor k (fun _ => g)‖)*
        ‖rawTensor k (fun _ => f)-rawTensor k (fun _ => g)‖ := quadratic_operator_sub_bound M _ _
    _ ≤ A*(‖f‖^k+‖g‖^k)*((k:ℝ)*(max ‖f‖ ‖g‖)^(k-1)*‖f-g‖) := by
      simp only [rawTensor_norm,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      gcongr
    _ = (k:ℝ)*A*((‖f‖^k+‖g‖^k)*(max ‖f‖ ‖g‖)^(k-1))*‖f-g‖ := by ring
    _ ≤ _ := by gcongr

theorem measurable_fieldDensityPolynomial {k : ℕ} (F : Coordinates k → ℝ) (hF : Measurable F)
    {A : ℝ} (hbound : ∀ x, |F x| ≤ A) : Measurable (fieldDensityPolynomial F) :=
  (continuous_fieldDensityPolynomial F hF hbound).measurable

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace Spatial.Analysis

theorem fieldDensityMeasure_mass (f : Spatial.OnePhonon) :
    (fieldDensityMeasure f).real univ = ‖f‖^2 := by
  have hi := (Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all volume (fun x => sq_nonneg ‖f x‖))
  unfold Measure.real fieldDensityMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← he,ENNReal.toReal_ofReal
    (integral_nonneg (fun x => sq_nonneg ‖f x‖))]
  exact (l2_norm_sq (𝕜 := ℂ) f).symm

def normalizedFieldDensityMeasure (f : Spatial.OnePhonon) : Measure Spatial.EuclideanSpace3 :=
  (‖f‖₊^2)⁻¹ • fieldDensityMeasure f

instance (f : Spatial.OnePhonon) : IsFiniteMeasure (normalizedFieldDensityMeasure f) := by
  unfold normalizedFieldDensityMeasure
  infer_instance

theorem normalizedFieldDensityMeasure_isProbability (f : Spatial.OnePhonon) (hf : f ≠ 0) :
    IsProbabilityMeasure (normalizedFieldDensityMeasure f) := by
  apply isProbabilityMeasure_iff_real.mpr
  have hn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  simp [normalizedFieldDensityMeasure,fieldDensityMeasure_mass,hn]

theorem fieldDensityMeasure_eq_mass_smul_normalized (f : Spatial.OnePhonon) (hf : f ≠ 0) :
    fieldDensityMeasure f = (‖f‖₊^2) • normalizedFieldDensityMeasure f := by
  have hc : (‖f‖₊^2) ≠ 0 := pow_ne_zero 2 (nnNorm_ne_zero_iff.mpr hf)
  rw [normalizedFieldDensityMeasure,smul_smul,mul_inv_cancel₀ hc,one_smul]

theorem pekarChosenField_mass_pos : 0 < ‖StrongCoupling.Pekar.centeredField‖^2 := by
  have hu : StrongCoupling.Pekar.centeredMinimizer ≠ 0 := by
    intro hz
    have hm := StrongCoupling.Pekar.centeredMinimizer_mass
    rw [hz] at hm
    simpa using hm
  exact StrongCoupling.Pekar.norm_optimalField_sq_pos StrongCoupling.Pekar.centeredMinimizer hu

theorem pekarChosenField_ne_zero : StrongCoupling.Pekar.centeredField ≠ 0 := by
  intro hz
  have hp := pekarChosenField_mass_pos
  rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
  exact (lt_irrefl _ hp)

def pekarProbabilityDensity : Measure Spatial.EuclideanSpace3 :=
  normalizedFieldDensityMeasure StrongCoupling.Pekar.centeredField

instance : IsProbabilityMeasure pekarProbabilityDensity :=
  normalizedFieldDensityMeasure_isProbability _ pekarChosenField_ne_zero

theorem pekarDensityMeasure_eq_mass_smul_probability :
    fieldDensityMeasure StrongCoupling.Pekar.centeredField = (‖StrongCoupling.Pekar.centeredField‖₊^2) • pekarProbabilityDensity :=
  fieldDensityMeasure_eq_mass_smul_normalized _ pekarChosenField_ne_zero

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis

/-- Same literal test functions and distance, now for variable finite mass. -/
theorem BoundedLipschitzTest.integrable_finite (f : BoundedLipschitzTest)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] : Integrable f ν := by
  apply (integrable_const (1:ℝ)).mono' f.lipschitz.continuous.aestronglyMeasurable
  exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using f.abs_le_one x)

theorem BoundedLipschitzTest.abs_integral_le_mass (f : BoundedLipschitzTest)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] : |∫ x, f x ∂ν| ≤ ν.real univ := by
  simpa only [Real.norm_eq_abs,one_mul] using
    norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => f x) (C := 1)
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using f.abs_le_one x))

theorem boundedLipschitzDistance_range_bdd_finite (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] :
    BddAbove (Set.range (fun f : BoundedLipschitzTest => |(∫ x, f x ∂ν)-(∫ x, f x ∂σ)|)) := by
  refine ⟨ν.real univ+σ.real univ,?_⟩
  rintro _ ⟨f,rfl⟩
  exact (abs_sub _ _).trans (add_le_add (f.abs_integral_le_mass ν) (f.abs_integral_le_mass σ))

theorem boundedLipschitzDistance_test_le_finite (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] (f : BoundedLipschitzTest) :
    |(∫ x, f x ∂ν)-(∫ x, f x ∂σ)| ≤ boundedLipschitzDistance ν σ :=
  le_csSup (boundedLipschitzDistance_range_bdd_finite ν σ) (Set.mem_range_self f)

theorem boundedLipschitzDistance_nonneg_finite (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] : 0 ≤ boundedLipschitzDistance ν σ :=
  (abs_nonneg _).trans (boundedLipschitzDistance_test_le_finite ν σ zeroBoundedLipschitzTest)

theorem boundedLipschitzDistance_le_mass_sum (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] : boundedLipschitzDistance ν σ ≤ ν.real univ+σ.real univ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  exact (abs_sub _ _).trans (add_le_add (f.abs_integral_le_mass ν) (f.abs_integral_le_mass σ))

theorem boundedLipschitzDistance_triangle_finite (ν σ ρ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ρ] :
    boundedLipschitzDistance ν ρ ≤ boundedLipschitzDistance ν σ+boundedLipschitzDistance σ ρ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (boundedLipschitzDistance_test_le_finite ν σ f)
    (boundedLipschitzDistance_test_le_finite σ ρ f))

theorem boundedLipschitzTest_scaled_difference (ν σ : Measure Spatial.EuclideanSpace3)
    (c : ℝ≥0) (f : BoundedLipschitzTest) :
    |(∫ x, f x ∂c • ν)-(∫ x, f x ∂c • σ)| = (c:ℝ)*|(∫ x, f x ∂ν)-(∫ x, f x ∂σ)| := by
  rw [integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  simp only [NNReal.smul_def,smul_eq_mul,← mul_sub,abs_mul,abs_of_nonneg c.coe_nonneg]

theorem boundedLipschitzDistance_smul (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] (c : ℝ≥0) :
    boundedLipschitzDistance (c • ν) (c • σ) = (c:ℝ)*boundedLipschitzDistance ν σ := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_smul,NNReal.coe_zero,zero_mul,boundedLipschitzDistance_self]
  have hp : 0 < (c:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨f,rfl⟩
    dsimp only
    rw [boundedLipschitzTest_scaled_difference]
    exact mul_le_mul_of_nonneg_left (boundedLipschitzDistance_test_le_finite ν σ f) c.coe_nonneg
  · have hb : boundedLipschitzDistance ν σ ≤ boundedLipschitzDistance (c • ν) (c • σ)/(c:ℝ) := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨f,rfl⟩
      apply (le_div_iff₀ hp).mpr
      have ht := boundedLipschitzDistance_test_le_finite (c • ν) (c • σ) f
      rw [boundedLipschitzTest_scaled_difference] at ht
      simpa only [mul_comm] using ht
    have ht := (le_div_iff₀ hp).mp hb
    simpa only [mul_comm] using ht

end Spatial.Analysis

end
end
