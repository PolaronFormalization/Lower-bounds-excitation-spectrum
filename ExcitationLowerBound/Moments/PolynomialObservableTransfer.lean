import ExcitationLowerBound.Moments.PekarNearestTranslateSelector
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Classical.Stability.Field
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Polynomial Observable Transfer
-/

section

/-! Transfer through the one fixed Borel nearest-translate selector. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace Spatial.Analysis
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

private theorem orbit_weight_cauchy
    (law : Measure Spatial.OnePhonon) [IsProbabilityMeasure law]
    (W : Spatial.OnePhonon → ℝ) (hW0 : ∀ f, 0 ≤ W f)
    (hW : MemLp W 2 law) (hD : MemLp StrongCoupling.Pekar.fieldOrbitDistance 2 law)
    (A0 L0 η : ℝ) (hη : 0 ≤ η)
    (hA : (∫ f, (StrongCoupling.Pekar.fieldOrbitDistance f)^2 ∂law) ≤ A0)
    (hL : (∫ f, (W f)^2 ∂law) ≤ L0) :
    Integrable (fun f => W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η)) law ∧
    (∫ f, W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η) ∂law) ≤
      Real.sqrt L0*(Real.sqrt A0+η) := by
  have hWi : Integrable W law := hW.integrable (by norm_num)
  have hi := (hW.integrable_mul hD).add (hWi.mul_const η)
  have he (f : Spatial.OnePhonon) : W f*StrongCoupling.Pekar.fieldOrbitDistance f+W f*η =
      W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η) := by ring
  refine ⟨hi.congr (Eventually.of_forall he),?_⟩
  have hc : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hW' : MemLp W (ENNReal.ofReal (2:ℝ)) law := by simpa using hW
  have hD' : MemLp StrongCoupling.Pekar.fieldOrbitDistance (ENNReal.ofReal (2:ℝ)) law := by simpa using hD
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hc (Eventually.of_forall hW0)
    (Eventually.of_forall StrongCoupling.Pekar.fieldOrbitDistance_nonneg) hW' hD'
  have hCS' : (∫ f, W f*StrongCoupling.Pekar.fieldOrbitDistance f ∂law) ≤
      Real.sqrt (∫ f, (W f)^2 ∂law)*Real.sqrt (∫ f, (StrongCoupling.Pekar.fieldOrbitDistance f)^2 ∂law) := by
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using hCS
  have hOne : MemLp (fun _ : Spatial.OnePhonon => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) law := memLp_const _
  have hC1 := integral_mul_le_Lp_mul_Lq_of_nonneg hc (Eventually.of_forall hW0)
    (Eventually.of_forall (fun _ => zero_le_one)) hW' hOne
  have hC1' : (∫ f, W f ∂law) ≤ Real.sqrt (∫ f, (W f)^2 ∂law) := by
    simpa only [mul_one,Real.rpow_two,one_pow,integral_const,probReal_univ,one_smul,
      Real.one_rpow,Real.sqrt_eq_rpow] using hC1
  have hCSb : (∫ f, W f*StrongCoupling.Pekar.fieldOrbitDistance f ∂law) ≤ Real.sqrt L0*Real.sqrt A0 :=
    hCS'.trans (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hA)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hWb : (∫ f, W f ∂law) ≤ Real.sqrt L0 := hC1'.trans (Real.sqrt_le_sqrt hL)
  have hint : (∫ f, W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η) ∂law) =
      (∫ f, W f*StrongCoupling.Pekar.fieldOrbitDistance f ∂law)+η*(∫ f, W f ∂law) := by
    rw [show (fun f => W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η)) =
      (fun f => W f*StrongCoupling.Pekar.fieldOrbitDistance f+W f*η) from funext (fun f => (he f).symm)]
    calc
      _ = (∫ f, W f*StrongCoupling.Pekar.fieldOrbitDistance f ∂law)+(∫ f, W f*η ∂law) :=
        integral_add (hW.integrable_mul hD) (hWi.mul_const η)
      _ = _ := by rw [integral_mul_const]; ring
  rw [hint,mul_add]
  have heta : η*(∫ f, W f ∂law) ≤ Real.sqrt L0*η :=
    (mul_le_mul_of_nonneg_left hWb hη).trans_eq (mul_comm η (Real.sqrt L0))
  exact add_le_add hCSb heta

/-- The single center law is fixed BEFORE choosing a degree, kernel or shift. -/
def pekarNearestTranslateLaw (η : ℝ) (law : Measure Spatial.OnePhonon) : Measure Spatial.EuclideanSpace3 :=
  Measure.map (pekarNearestTranslateSelector η) law

def selectedPekarField (η : ℝ) (f : Spatial.OnePhonon) : Spatial.OnePhonon :=
  StrongCoupling.Analysis.Sobolev.lpTranslation 2 (pekarNearestTranslateSelector η f) StrongCoupling.Pekar.centeredField

theorem measurable_selectedPekarField (η : ℝ) : Measurable (selectedPekarField η) :=
  (StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) StrongCoupling.Pekar.centeredField).measurable.comp
    (measurable_pekarNearestTranslateSelector η)

theorem selectedPekarField_norm (η : ℝ) (f : Spatial.OnePhonon) :
    ‖selectedPekarField η f‖ = ‖StrongCoupling.Pekar.centeredField‖ :=
  (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (pekarNearestTranslateSelector η f)).norm_map _

theorem selectedPekarField_distance (η : ℝ) (hη : 0 < η) (f : Spatial.OnePhonon) :
    ‖f-selectedPekarField η f‖ < StrongCoupling.Pekar.fieldOrbitDistance f+η :=
  (pekarNearestTranslateSelector_spec η hη f).1

theorem pekarNearestTranslateLaw_isProbability (η : ℝ) (law : Measure Spatial.OnePhonon)
    [IsProbabilityMeasure law] : IsProbabilityMeasure (pekarNearestTranslateLaw η law) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pekarNearestTranslateSelector η).aemeasurable).mpr inferInstance

theorem pekarNearestTranslateLaw_integral (η : ℝ) (law : Measure Spatial.OnePhonon)
    (H : Spatial.EuclideanSpace3 → ℝ) (hH : Measurable H) :
    (∫ q, H q ∂pekarNearestTranslateLaw η law) =
      ∫ f, H (pekarNearestTranslateSelector η f) ∂law :=
  integral_map (measurable_pekarNearestTranslateSelector η).aemeasurable hH.aestronglyMeasurable

private theorem norm_power_integrable_of_moment
    (law : Measure Spatial.OnePhonon) {p r : ℕ} (hrp : r ≤ p)
    (hi : Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^p) law) :
    Integrable (fun f : Spatial.OnePhonon => ‖f‖^r) law := by
  apply hi.mono' (continuous_norm.pow r).aestronglyMeasurable
  exact Eventually.of_forall (fun f => by
    change ‖(‖f‖^r:ℝ)‖ ≤ (1+‖f‖)^p
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg f) r)]
    exact (pow_le_pow_left₀ (norm_nonneg f) (le_add_of_nonneg_left zero_le_one) r).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg f]) hrp))

theorem fieldDensityPolynomial_integrable_of_moment {k p : ℕ}
    (law : Measure Spatial.OnePhonon) (hkp : 2*k ≤ p)
    (hi : Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^p) law)
    (F : Spatial.Bosons.Coordinates k → ℝ) (hF : Measurable F)
    {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A) :
    Integrable (fieldDensityPolynomial F) law := by
  apply ((norm_power_integrable_of_moment law hkp hi).const_mul A).mono'
    (measurable_fieldDensityPolynomial F hF hbound).aestronglyMeasurable
  exact Eventually.of_forall (fun f => by
    simpa only [Real.norm_eq_abs] using fieldDensityPolynomial_abs_le F hF hA hbound f)

theorem fieldDensityPolynomial_selected_sub_le {k : ℕ} (hk : 0 < k)
    (F : Spatial.Bosons.Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, |F x| ≤ A) (η : ℝ) (hη : 0 < η) (f : Spatial.OnePhonon) :
    |fieldDensityPolynomial F f-fieldDensityPolynomial F (selectedPekarField η f)| ≤
      (k:ℝ)*A*(‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1)*(StrongCoupling.Pekar.fieldOrbitDistance f+η) := by
  have ht := fieldDensityPolynomial_sub_le hk F hF hA hbound f (selectedPekarField η f)
  rw [selectedPekarField_norm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (selectedPekarField_distance η hη f).le
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hA)
      (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)))

private theorem selector_polynomial_weight_bound (M k : ℕ) (hkM : k ≤ M) (f : Spatial.OnePhonon) :
    (‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1) ≤
      (1+‖StrongCoupling.Pekar.centeredField‖)^(2*M-1)*(1+‖f‖)^(2*M-1) := by
  have hb : ‖f‖+‖StrongCoupling.Pekar.centeredField‖ ≤ (1+‖StrongCoupling.Pekar.centeredField‖)*(1+‖f‖) := by
    nlinarith [mul_nonneg (norm_nonneg f) (norm_nonneg StrongCoupling.Pekar.centeredField)]
  have he : 2*k-1 ≤ 2*M-1 := by omega
  calc
    _ ≤ ((1+‖StrongCoupling.Pekar.centeredField‖)*(1+‖f‖))^(2*k-1) :=
      pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hb _
    _ = (1+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1)*(1+‖f‖)^(2*k-1) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul
      (pow_le_pow_right₀ (by linarith [norm_nonneg StrongCoupling.Pekar.centeredField]) he)
      (pow_le_pow_right₀ (by linarith [norm_nonneg f]) he)
      (pow_nonneg (by linarith [norm_nonneg f]) _)
      (pow_nonneg (by linarith [norm_nonneg StrongCoupling.Pekar.centeredField]) _)

private theorem selector_polynomial_weight_sq_le (M k : ℕ) (hkM : k ≤ M) (f : Spatial.OnePhonon) :
    ((‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1))^2 ≤
      ((1+‖StrongCoupling.Pekar.centeredField‖)^(2*M-1))^2*(1+‖f‖)^(4*M-2) := by
  calc
    _ ≤ ((1+‖StrongCoupling.Pekar.centeredField‖)^(2*M-1)*(1+‖f‖)^(2*M-1))^2 :=
      pow_le_pow_left₀ (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
        (selector_polynomial_weight_bound M k hkM f) 2
    _ = _ := by
      simp only [mul_pow,← pow_mul]
      rw [show (2*M-1)*2 = 4*M-2 by omega]

private theorem selector_polynomial_weight_moments
    (law : Measure Spatial.OnePhonon) (M k : ℕ) (hkM : k ≤ M) (L0 : ℝ)
    (hi : Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^(4*M-2)) law)
    (hb : (∫ f : Spatial.OnePhonon, (1+‖f‖)^(4*M-2) ∂law) ≤ L0) :
    MemLp (fun f : Spatial.OnePhonon => (‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1)) 2 law ∧
    (∫ f : Spatial.OnePhonon, ((‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1))^2 ∂law) ≤
      ((1+‖StrongCoupling.Pekar.centeredField‖)^(2*M-1))^2*L0 := by
  let B : ℝ := (1+‖StrongCoupling.Pekar.centeredField‖)^(2*M-1)
  have hc : Continuous (fun f : Spatial.OnePhonon => (‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1)) :=
    (continuous_norm.add continuous_const).pow _
  have hiW : Integrable (fun f : Spatial.OnePhonon => ((‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1))^2) law := by
    apply (hi.const_mul (B^2)).mono' (hc.pow 2).aestronglyMeasurable
    exact Eventually.of_forall (fun f => by
      change ‖((‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1))^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact selector_polynomial_weight_sq_le M k hkM f)
  refine ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_,?_⟩
  · simpa only [Real.norm_eq_abs,sq_abs] using hiW
  · have hh := integral_mono hiW (hi.const_mul (B^2)) (selector_polynomial_weight_sq_le M k hkM)
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg B))

/-- Uniform density-polynomial transfer to the ONE fixed center law.
Finiteness of both input moments is explicit, as required for nonnegative
moment hypotheses rather than the default value of a nonintegrable integral. -/
theorem polynomialObservableTransfer (M : ℕ) (hM : 1 ≤ M) (L0 : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (law : Measure Spatial.OnePhonon) (hprob : IsProbabilityMeasure law)
      (A0 η : ℝ), 0 < η →
      Integrable (fun f : Spatial.OnePhonon => (StrongCoupling.Pekar.fieldOrbitDistance f)^2) law →
      (∫ f : Spatial.OnePhonon, (StrongCoupling.Pekar.fieldOrbitDistance f)^2 ∂law) ≤ A0 →
      Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^(4*M-2)) law →
      (∫ f : Spatial.OnePhonon, (1+‖f‖)^(4*M-2) ∂law) ≤ L0 →
      IsProbabilityMeasure (pekarNearestTranslateLaw η law) ∧
      ∀ (k : ℕ), 1 ≤ k → k ≤ M → ∀ (F : Spatial.Bosons.Coordinates k → ℝ), Measurable F →
      ∀ (A : ℝ), 0 ≤ A → (∀ x, |F x| ≤ A) →
        Integrable (fieldDensityPolynomial F) law ∧
        Integrable (fun q : Spatial.EuclideanSpace3 => fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField))
          (pekarNearestTranslateLaw η law) ∧
        |(∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f ∂law) -
          (∫ q : Spatial.EuclideanSpace3, fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)
            ∂pekarNearestTranslateLaw η law)| ≤ C*A*(Real.sqrt A0+η) := by
  let B : ℝ := (1+‖StrongCoupling.Pekar.centeredField‖)^(2*M-1)
  let C : ℝ := 1+(M:ℝ)*B*Real.sqrt L0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro law hprob A0 η hη hiD hbD hiMoment hbMoment
  let : IsProbabilityMeasure law := hprob
  have hd : Continuous StrongCoupling.Pekar.fieldOrbitDistance := Metric.continuous_infDist_pt _
  have hD : MemLp StrongCoupling.Pekar.fieldOrbitDistance 2 law := by
    apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mpr
    simpa only [Real.norm_eq_abs,sq_abs] using hiD
  refine ⟨pekarNearestTranslateLaw_isProbability η law,?_⟩
  intro k hk hkM F hF A hA hbound
  have hk0 : 0 < k := by omega
  have hiPhi : Integrable (fieldDensityPolynomial F) law :=
    fieldDensityPolynomial_integrable_of_moment law (by omega : 2*k ≤ 4*M-2) hiMoment F hF hA hbound
  have hiSel : Integrable (fun f : Spatial.OnePhonon => fieldDensityPolynomial F (selectedPekarField η f)) law := by
    apply (integrable_const (A*‖StrongCoupling.Pekar.centeredField‖^(2*k))).mono'
      ((measurable_fieldDensityPolynomial F hF hbound).comp (measurable_selectedPekarField η)).aestronglyMeasurable
    exact Eventually.of_forall (fun f => by
      have hb := fieldDensityPolynomial_abs_le F hF hA hbound (selectedPekarField η f)
      rw [selectedPekarField_norm] at hb
      simpa only [Real.norm_eq_abs,Function.comp_def] using hb)
  let H : Spatial.EuclideanSpace3 → ℝ := fun q => fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)
  have hH : Measurable H := ((continuous_fieldDensityPolynomial F hF hbound).comp
    (StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) StrongCoupling.Pekar.centeredField)).measurable
  have hiH : Integrable H (pekarNearestTranslateLaw η law) :=
    (integrable_map_measure hH.aestronglyMeasurable
      (measurable_pekarNearestTranslateSelector η).aemeasurable).mpr hiSel
  refine ⟨hiPhi,hiH,?_⟩
  let W : Spatial.OnePhonon → ℝ := fun f => (‖f‖+‖StrongCoupling.Pekar.centeredField‖)^(2*k-1)
  have hw := selector_polynomial_weight_moments law M k hkM L0 hiMoment hbMoment
  have hcw := orbit_weight_cauchy law W (fun f => pow_nonneg
    (add_nonneg (norm_nonneg f) (norm_nonneg StrongCoupling.Pekar.centeredField)) _) hw.1 hD A0 (B^2*L0) η hη.le hbD hw.2
  have hcb : (∫ f, W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η) ∂law) ≤ B*Real.sqrt L0*(Real.sqrt A0+η) := by
    simpa only [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB] using hcw.2
  have hiBound : Integrable (fun f => (k:ℝ)*A*(W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η))) law :=
    hcw.1.const_mul ((k:ℝ)*A)
  have hpt (f : Spatial.OnePhonon) :
      |fieldDensityPolynomial F f-fieldDensityPolynomial F (selectedPekarField η f)| ≤
        (k:ℝ)*A*(W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η)) := by
    simpa only [W,mul_assoc] using fieldDensityPolynomial_selected_sub_le hk0 F hF hA hbound η hη f
  have hiAbs : Integrable (fun f : Spatial.OnePhonon =>
      |fieldDensityPolynomial F f-fieldDensityPolynomial F (selectedPekarField η f)|) law := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hiPhi.sub hiSel).norm
  have hmap : (∫ q : Spatial.EuclideanSpace3, H q ∂pekarNearestTranslateLaw η law) =
      ∫ f : Spatial.OnePhonon, fieldDensityPolynomial F (selectedPekarField η f) ∂law :=
    pekarNearestTranslateLaw_integral η law H hH
  have hsub : (∫ f : Spatial.OnePhonon,
      fieldDensityPolynomial F f-fieldDensityPolynomial F (selectedPekarField η f) ∂law) =
      (∫ f, fieldDensityPolynomial F f ∂law)-(∫ f, fieldDensityPolynomial F (selectedPekarField η f) ∂law) :=
    integral_sub hiPhi hiSel
  have hcoef : (k:ℝ)*B*Real.sqrt L0 ≤ C := by
    calc
      _ ≤ (M:ℝ)*B*Real.sqrt L0 := by gcongr
      _ ≤ _ := by dsimp only [C]; linarith
  calc
    _ = |(∫ f, fieldDensityPolynomial F f ∂law)-
        (∫ f, fieldDensityPolynomial F (selectedPekarField η f) ∂law)| :=
      congrArg (fun r : ℝ => |(∫ f, fieldDensityPolynomial F f ∂law)-r|) hmap
    _ = |∫ f, fieldDensityPolynomial F f-fieldDensityPolynomial F (selectedPekarField η f) ∂law| :=
      congrArg abs hsub.symm
    _ ≤ ∫ f, |fieldDensityPolynomial F f-fieldDensityPolynomial F (selectedPekarField η f)| ∂law := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := law) (fun f => fieldDensityPolynomial F f-fieldDensityPolynomial F (selectedPekarField η f))
    _ ≤ ∫ f, (k:ℝ)*A*(W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η)) ∂law := integral_mono hiAbs hiBound hpt
    _ = (k:ℝ)*A*(∫ f, W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η) ∂law) := integral_const_mul _ _
    _ ≤ (k:ℝ)*A*(B*Real.sqrt L0*(Real.sqrt A0+η)) :=
      mul_le_mul_of_nonneg_left hcb (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = ((k:ℝ)*B*Real.sqrt L0)*A*(Real.sqrt A0+η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hA)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)

private theorem shifted_norm_square_sub_bound (f g b : Spatial.OnePhonon) :
    |‖f-b‖^2-‖g-b‖^2| ≤ (‖f‖+‖g‖+2*‖b‖)*‖f-g‖ := by
  have hd := abs_norm_sub_norm_le (f-b) (g-b)
  have he : (f-b)-(g-b) = f-g := by abel
  rw [he] at hd
  have hs : ‖f-b‖+‖g-b‖ ≤ ‖f‖+‖g‖+2*‖b‖ := by
    linarith [norm_sub_le f b,norm_sub_le g b]
  calc
    _ = |‖f-b‖-‖g-b‖| *(‖f-b‖+‖g-b‖) := by
      rw [show ‖f-b‖^2-‖g-b‖^2 = (‖f-b‖-‖g-b‖)*(‖f-b‖+‖g-b‖) by ring,
        abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ ‖f-g‖*(‖f-b‖+‖g-b‖) := mul_le_mul_of_nonneg_right hd
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ‖f-g‖*(‖f‖+‖g‖+2*‖b‖) := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = _ := mul_comm _ _

private theorem shifted_weight_sq_le (M : ℕ) (hM : 1 ≤ M) (b f : Spatial.OnePhonon) :
    (‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)^2 ≤
      (1+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)^2*(1+‖f‖)^(4*M-2) := by
  have hbase : ‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖ ≤
      (1+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)*(1+‖f‖) := by
    nlinarith [mul_nonneg (norm_nonneg f) (norm_nonneg StrongCoupling.Pekar.centeredField),
      mul_nonneg (norm_nonneg f) (norm_nonneg b)]
  calc
    _ ≤ ((1+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)*(1+‖f‖))^2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    _ = (1+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)^2*(1+‖f‖)^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg f]) (by omega : 2 ≤ 4*M-2)) (sq_nonneg _)

private theorem shifted_weight_moments (law : Measure Spatial.OnePhonon)
    (M : ℕ) (hM : 1 ≤ M) (b : Spatial.OnePhonon) (L0 : ℝ)
    (hi : Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^(4*M-2)) law)
    (hb : (∫ f : Spatial.OnePhonon, (1+‖f‖)^(4*M-2) ∂law) ≤ L0) :
    MemLp (fun f : Spatial.OnePhonon => ‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖) 2 law ∧
    (∫ f : Spatial.OnePhonon, (‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)^2 ∂law) ≤
      (1+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)^2*L0 := by
  let D : ℝ := 1+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖
  have hc : Continuous (fun f : Spatial.OnePhonon => ‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖) :=
    (continuous_norm.add continuous_const).add continuous_const
  have hiW : Integrable (fun f : Spatial.OnePhonon => (‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)^2) law := by
    apply (hi.const_mul (D^2)).mono' (hc.pow 2).aestronglyMeasurable
    exact Eventually.of_forall (fun f => by
      change ‖(‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖)^2‖ ≤ D^2*(1+‖f‖)^(4*M-2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact shifted_weight_sq_le M hM b f)
  refine ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_,?_⟩
  · simpa only [Real.norm_eq_abs,sq_abs] using hiW
  · have hh := integral_mono hiW (hi.const_mul (D^2)) (shifted_weight_sq_le M hM b)
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg D))

/-- Shifted squared norms transfer through the VERY same center law. The
constant is selected before M, the probability law, A0 or eta. -/
theorem shiftedNormObservableTransfer (b : Spatial.OnePhonon) (L0 : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M →
      ∀ (law : Measure Spatial.OnePhonon) (hprob : IsProbabilityMeasure law) (A0 η : ℝ), 0 < η →
      Integrable (fun f : Spatial.OnePhonon => (StrongCoupling.Pekar.fieldOrbitDistance f)^2) law →
      (∫ f : Spatial.OnePhonon, (StrongCoupling.Pekar.fieldOrbitDistance f)^2 ∂law) ≤ A0 →
      Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^(4*M-2)) law →
      (∫ f : Spatial.OnePhonon, (1+‖f‖)^(4*M-2) ∂law) ≤ L0 →
      Integrable (fun f : Spatial.OnePhonon => ‖f-b‖^2) law ∧
      Integrable (fun q : Spatial.EuclideanSpace3 => ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-b‖^2)
        (pekarNearestTranslateLaw η law) ∧
      |(∫ f : Spatial.OnePhonon, ‖f-b‖^2 ∂law)-
        (∫ q : Spatial.EuclideanSpace3, ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-b‖^2
          ∂pekarNearestTranslateLaw η law)| ≤ C*(Real.sqrt A0+η) := by
  let D : ℝ := 1+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖
  let C : ℝ := 1+D*Real.sqrt L0
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro M hM law hprob A0 η hη hiDist hbDist hiMoment hbMoment
  let : IsProbabilityMeasure law := hprob
  have hd : Continuous StrongCoupling.Pekar.fieldOrbitDistance := Metric.continuous_infDist_pt _
  have hDist : MemLp StrongCoupling.Pekar.fieldOrbitDistance 2 law := by
    apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mpr
    simpa only [Real.norm_eq_abs,sq_abs] using hiDist
  have hiS : Integrable (fun f : Spatial.OnePhonon => ‖f-b‖^2) law := by
    apply (hiMoment.const_mul ((1+‖b‖)^2)).mono'
      ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
    exact Eventually.of_forall (fun f => by
      change ‖(‖f-b‖^2:ℝ)‖ ≤ (1+‖b‖)^2*(1+‖f‖)^(4*M-2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hbase : ‖f-b‖ ≤ (1+‖b‖)*(1+‖f‖) := (norm_sub_le f b).trans (by
        nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg f)])
      calc
        _ ≤ ((1+‖b‖)*(1+‖f‖))^2 := pow_le_pow_left₀ (norm_nonneg _) hbase 2
        _ = (1+‖b‖)^2*(1+‖f‖)^2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [norm_nonneg f]) (by omega : 2 ≤ 4*M-2)) (sq_nonneg _))
  let H : Spatial.EuclideanSpace3 → ℝ := fun q => ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-b‖^2
  have hH : Measurable H := (((StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) StrongCoupling.Pekar.centeredField).sub
    continuous_const).norm.pow 2).measurable
  have hiSel : Integrable (fun f : Spatial.OnePhonon => ‖selectedPekarField η f-b‖^2) law := by
    apply (integrable_const ((‖StrongCoupling.Pekar.centeredField‖+‖b‖)^2)).mono'
      (hH.comp (measurable_pekarNearestTranslateSelector η)).aestronglyMeasurable
    exact Eventually.of_forall (fun f => by
      change ‖(‖selectedPekarField η f-b‖^2:ℝ)‖ ≤ (‖StrongCoupling.Pekar.centeredField‖+‖b‖)^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [selectedPekarField_norm] using norm_sub_le (selectedPekarField η f) b)
  have hiH : Integrable H (pekarNearestTranslateLaw η law) :=
    (integrable_map_measure hH.aestronglyMeasurable
      (measurable_pekarNearestTranslateSelector η).aemeasurable).mpr hiSel
  refine ⟨hiS,hiH,?_⟩
  let W : Spatial.OnePhonon → ℝ := fun f => ‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖
  have hw := shifted_weight_moments law M hM b L0 hiMoment hbMoment
  have hcw := orbit_weight_cauchy law W (fun f => by dsimp only [W]; positivity)
    hw.1 hDist A0 (D^2*L0) η hη.le hbDist hw.2
  have hcb : (∫ f, W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η) ∂law) ≤ D*Real.sqrt L0*(Real.sqrt A0+η) := by
    simpa only [Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD0] using hcw.2
  have hpt (f : Spatial.OnePhonon) : |‖f-b‖^2-‖selectedPekarField η f-b‖^2| ≤
      W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η) := by
    have hh := shifted_norm_square_sub_bound f (selectedPekarField η f) b
    rw [selectedPekarField_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (selectedPekarField_distance η hη f).le
      (by change 0 ≤ ‖f‖+‖StrongCoupling.Pekar.centeredField‖+2*‖b‖; positivity))
  have hiAbs : Integrable (fun f : Spatial.OnePhonon => |‖f-b‖^2-‖selectedPekarField η f-b‖^2|) law := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hiS.sub hiSel).norm
  have hmap : (∫ q : Spatial.EuclideanSpace3, H q ∂pekarNearestTranslateLaw η law) =
      ∫ f : Spatial.OnePhonon, ‖selectedPekarField η f-b‖^2 ∂law :=
    pekarNearestTranslateLaw_integral η law H hH
  have hsub : (∫ f : Spatial.OnePhonon, ‖f-b‖^2-‖selectedPekarField η f-b‖^2 ∂law) =
      (∫ f, ‖f-b‖^2 ∂law)-(∫ f, ‖selectedPekarField η f-b‖^2 ∂law) := integral_sub hiS hiSel
  calc
    _ = |(∫ f, ‖f-b‖^2 ∂law)-(∫ f, ‖selectedPekarField η f-b‖^2 ∂law)| :=
      congrArg (fun r : ℝ => |(∫ f, ‖f-b‖^2 ∂law)-r|) hmap
    _ = |∫ f, ‖f-b‖^2-‖selectedPekarField η f-b‖^2 ∂law| := congrArg abs hsub.symm
    _ ≤ ∫ f, |‖f-b‖^2-‖selectedPekarField η f-b‖^2| ∂law := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := law) (fun f => ‖f-b‖^2-‖selectedPekarField η f-b‖^2)
    _ ≤ ∫ f, W f*(StrongCoupling.Pekar.fieldOrbitDistance f+η) ∂law := integral_mono hiAbs hcw.1 hpt
    _ ≤ D*Real.sqrt L0*(Real.sqrt A0+η) := hcb
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)

end Spatial.Analysis

end
end
