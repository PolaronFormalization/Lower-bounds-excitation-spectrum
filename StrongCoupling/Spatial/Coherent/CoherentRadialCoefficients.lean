import StrongCoupling.Spatial.Coherent.CoherentRadialResolution

/-!
# Coherent Radial Coefficients
-/

section

/-! Polynomial absolute moments of a fixed coherent coefficient, for the
dominated-convergence argument in the divergent radial case. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate NNReal ENNReal Topology
namespace Spatial.Analysis

private theorem gaussianOccupationAmplitude_norm (n : ℕ) (z : ℂ) :
    ‖gaussianOccupationAmplitude n z‖ =
      Real.exp (-‖z‖^2/2) * (Real.sqrt (n.factorial:ℝ))⁻¹ * ‖z‖^n := by
  simp only [gaussianOccupationAmplitude,norm_mul,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.sqrt_nonneg _),RCLike.norm_conj]

theorem gaussianOccupationAmplitude_norm_integrable (n : ℕ) :
    Integrable (fun z : ℂ => ‖gaussianOccupationAmplitude n z‖) volume := by
  let a : ℝ := (Real.sqrt 2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have ha2 : a^2 = (2:ℝ)⁻¹ := by
    dsimp [a]
    rw [inv_pow,Real.sq_sqrt (by norm_num)]
  have hi : Integrable (fun z : ℂ => complexGaussianMonomial n 0 (a • z)) volume :=
    (integrable_comp_smul_iff volume (complexGaussianMonomial n 0) ha.ne').mpr
      (complexGaussianMonomial_integrable n 0)
  have he : (fun z : ℂ => ‖gaussianOccupationAmplitude n z‖) =
      fun z => ‖complexGaussianMonomial n 0 (a • z)‖ *
        (a^n * Real.sqrt (n.factorial:ℝ))⁻¹ := by
    funext z
    rw [gaussianOccupationAmplitude_norm]
    simp only [complexGaussianMonomial,pow_zero,mul_one,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_smul,Real.norm_of_nonneg ha.le]
    have hex : -(a*‖z‖)^2 = -‖z‖^2/2 := by rw [mul_pow,ha2]; ring
    rw [hex,mul_pow]
    have hf : Real.sqrt (n.factorial:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
  rw [he]
  exact hi.norm.mul_const _

private theorem gaussianOccupationAmplitude_norm_shift_two (n : ℕ) (z : ℂ) :
    ‖z‖^2 * ‖gaussianOccupationAmplitude n z‖ =
      (Real.sqrt ((n+2).factorial:ℝ)/Real.sqrt (n.factorial:ℝ)) *
        ‖gaussianOccupationAmplitude (n+2) z‖ := by
  rw [gaussianOccupationAmplitude_norm,gaussianOccupationAmplitude_norm,pow_add]
  have hf : Real.sqrt (n.factorial:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hg : Real.sqrt ((n+2).factorial:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp


theorem finiteGaussianOccupationAmplitude_norm_integrable {d : ℕ} (h : Fin d → ℕ) :
    Integrable (fun w : Fin d → ℂ => ‖finiteGaussianOccupationAmplitude h w‖) volume := by
  have hi : Integrable (fun w : Fin d → ℂ => ∏ j, ‖gaussianOccupationAmplitude (h j) (w j)‖) volume :=
    Integrable.fintype_prod (𝕜 := ℝ) (E := ℂ) (ι := Fin d)
      (f := fun j (z : ℂ) => ‖gaussianOccupationAmplitude (h j) z‖)
      (μ := fun _ : Fin d => (volume : Measure ℂ))
      (fun j => gaussianOccupationAmplitude_norm_integrable (h j))
  simpa only [finiteGaussianOccupationAmplitude,norm_prod] using hi

private theorem finiteGaussianOccupationAmplitude_norm_shift_two {d : ℕ} (h : Fin d → ℕ)
    (w : Fin d → ℂ) (j : Fin d) :
    ‖w j‖^2 * ‖finiteGaussianOccupationAmplitude h w‖ =
      (Real.sqrt ((h j+2).factorial:ℝ)/Real.sqrt ((h j).factorial:ℝ)) *
        ‖finiteGaussianOccupationAmplitude (Function.update h j (h j+2)) w‖ := by
  classical
  unfold finiteGaussianOccupationAmplitude
  rw [norm_prod,norm_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have he : (∏ k ∈ Finset.univ.erase j,
      ‖gaussianOccupationAmplitude (Function.update h j (h j+2) k) (w k)‖) =
      ∏ k ∈ Finset.univ.erase j, ‖gaussianOccupationAmplitude (h k) (w k)‖ := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [he,← mul_assoc,gaussianOccupationAmplitude_norm_shift_two]
  ring

def coherentAbsoluteRadialWeight {d : ℕ} (m : ℕ) (h : Fin d → ℕ) (w : Fin d → ℂ) : ℝ :=
  (∑ j, ‖w j‖^2)^m * ‖finiteGaussianOccupationAmplitude h w‖

private theorem coherentAbsoluteRadialWeight_succ {d : ℕ} (m : ℕ) (h : Fin d → ℕ)
    (w : Fin d → ℂ) :
    coherentAbsoluteRadialWeight (m+1) h w =
      ∑ j, (Real.sqrt ((h j+2).factorial:ℝ)/Real.sqrt ((h j).factorial:ℝ)) *
        coherentAbsoluteRadialWeight m (Function.update h j (h j+2)) w := by
  unfold coherentAbsoluteRadialWeight
  rw [pow_succ,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [finiteGaussianOccupationAmplitude_norm_shift_two]
  ring

/-- Every polynomial radial absolute moment of a fixed coherent coefficient
is integrable. This is the dominator required for coefficient recovery. -/
theorem coherentAbsoluteRadialWeight_integrable (m : ℕ) {d : ℕ} (h : Fin d → ℕ) :
    Integrable (coherentAbsoluteRadialWeight m h) volume := by
  classical
  induction m generalizing h with
  | zero =>
    have he : coherentAbsoluteRadialWeight 0 h = fun w => ‖finiteGaussianOccupationAmplitude h w‖ := by
      funext w
      simp [coherentAbsoluteRadialWeight]
    rw [he]
    exact finiteGaussianOccupationAmplitude_norm_integrable h
  | succ m ih =>
    have he : coherentAbsoluteRadialWeight (m+1) h = fun w : Fin d → ℂ =>
        ∑ j, (Real.sqrt ((h j+2).factorial:ℝ)/Real.sqrt ((h j).factorial:ℝ)) *
          coherentAbsoluteRadialWeight m (Function.update h j (h j+2)) w :=
      funext (coherentAbsoluteRadialWeight_succ m h)
    rw [he]
    exact integrable_finsetSum _ (fun j _ => (ih _).const_mul _)

theorem finiteGaussianOccupationAmplitude_radial_norm_integrable (m : ℕ) {d : ℕ}
    (h : Fin d → ℕ) :
    Integrable (fun w : Fin d → ℂ => ‖finiteGaussianOccupationAmplitude h w‖)
      (coherentRadialMeasure d m) := by
  apply (integrable_withDensity_iff_integrable_smul
    (continuous_coherentRadialDensity m).measurable).mpr
  convert coherentAbsoluteRadialWeight_integrable m h using 1
  funext w
  rfl

end Spatial.Analysis

end
end

section

/-! Coefficient recovery and the divergent-series part of radial resolution. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal ENNReal Topology
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def finiteCoherentCoefficientTest {d : ℕ} (r : Fin d → ℕ) (v : E)
    (u : lp (fun _ : Fin d → ℕ => E) 2) (F : Finset (Fin d → ℕ)) (w : Fin d → ℂ) : ℂ :=
  ⟪finiteGaussianOccupationAmplitude r w • v,finiteCoherentExpansion F (fun h => u h) w⟫_ℂ

omit [CompleteSpace E] in
private theorem finiteCoherentCoefficientTest_expansion {d : ℕ} (r : Fin d → ℕ) (v : E)
    (u : lp (fun _ : Fin d → ℕ => E) 2) (F : Finset (Fin d → ℕ)) :
    finiteCoherentCoefficientTest r v u F = fun w : Fin d → ℂ =>
      ∑ s ∈ F, (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) *
        finiteGaussianOccupationAmplitude s w) * ⟪v,u s⟫_ℂ := by
  funext w
  unfold finiteCoherentCoefficientTest finiteCoherentExpansion
  rw [inner_sum]
  simp_rw [inner_smul_left,inner_smul_right]
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem finiteCoherentCoefficientTest_integrable {d : ℕ} (m : ℕ)
    (r : Fin d → ℕ) (v : E) (u : lp (fun _ : Fin d → ℕ => E) 2)
    (F : Finset (Fin d → ℕ)) :
    Integrable (finiteCoherentCoefficientTest r v u F) (coherentRadialMeasure d m) := by
  rw [finiteCoherentCoefficientTest_expansion]
  exact integrable_finsetSum _ (fun s _ => (coherentRadialAmplitude_pair_integrable m r s).mul_const _)

private theorem integral_finiteCoherentCoefficientTest {d : ℕ} (m : ℕ)
    (r : Fin d → ℕ) (v : E) (u : lp (fun _ : Fin d → ℕ => E) 2)
    (F : Finset (Fin d → ℕ)) :
    (∫ w : Fin d → ℂ, finiteCoherentCoefficientTest r v u F w ∂coherentRadialMeasure d m) =
      if r ∈ F then Complex.ofReal (Real.pi^d * coherentRadialOccupationFactor m r) * ⟪v,u r⟫_ℂ else 0 := by
  classical
  rw [finiteCoherentCoefficientTest_expansion,integral_finsetSum _
    (fun s _ => (coherentRadialAmplitude_pair_integrable m r s).mul_const _)]
  simp_rw [integral_mul_const,integral_coherentRadialAmplitude_pair]
  by_cases hr : r ∈ F
  · simp [hr]
  · simp [hr]

/-- Recovery of each weighted coefficient on every Hilbert vector, before
assuming any finiteness of its radial moment. -/
theorem coherentOccupationEvaluation_radial_coefficient {d : ℕ} (m : ℕ)
    (r : Fin d → ℕ) (v : E) (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (∫ w : Fin d → ℂ, ⟪finiteGaussianOccupationAmplitude r w • v,
      coherentOccupationEvaluation w u⟫_ℂ ∂coherentRadialMeasure d m) =
      Complex.ofReal (Real.pi^d * coherentRadialOccupationFactor m r) * ⟪v,u r⟫_ℂ := by
  classical
  let B : (Fin d → ℂ) → ℝ := fun w =>
    ‖finiteGaussianOccupationAmplitude r w‖ * ‖v‖ * ‖u‖
  have hB : Integrable B (coherentRadialMeasure d m) :=
    ((finiteGaussianOccupationAmplitude_radial_norm_integrable m r).mul_const _).mul_const _
  have hdom (F : Finset (Fin d → ℕ)) (w : Fin d → ℂ) :
      ‖finiteCoherentCoefficientTest r v u F w‖ ≤ B w := by
    unfold finiteCoherentCoefficientTest
    calc
      _ ≤ ‖finiteGaussianOccupationAmplitude r w • v‖ *
          ‖finiteCoherentExpansion F (fun h => u h) w‖ := norm_inner_le_norm _ _
      _ ≤ ‖finiteGaussianOccupationAmplitude r w • v‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_left (finiteCoherentExpansion_norm_le F w u) (norm_nonneg _)
      _ = _ := by rw [norm_smul]
  have hlim (w : Fin d → ℂ) : Tendsto (fun F => finiteCoherentCoefficientTest r v u F w)
      atTop (𝓝 ⟪finiteGaussianOccupationAmplitude r w • v,coherentOccupationEvaluation w u⟫_ℂ) :=
    ((innerSL ℂ (finiteGaussianOccupationAmplitude r w • v)).continuous.tendsto _).comp
      (finiteCoherentExpansion_tendsto w u)
  have hint := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall (fun F => (finiteCoherentCoefficientTest_integrable m r v u F).aestronglyMeasurable))
    (Eventually.of_forall (fun F => Eventually.of_forall (hdom F))) hB
    (Eventually.of_forall hlim)
  have hconst : Tendsto (fun F : Finset (Fin d → ℕ) =>
      ∫ w : Fin d → ℂ, finiteCoherentCoefficientTest r v u F w ∂coherentRadialMeasure d m) atTop
      (𝓝 (Complex.ofReal (Real.pi^d * coherentRadialOccupationFactor m r) * ⟪v,u r⟫_ℂ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({r} : Finset (Fin d → ℕ))] with F hF
    rw [integral_finiteCoherentCoefficientTest,ite_eq_left (hF (Finset.mem_singleton_self r))]
  exact tendsto_nhds_unique hint hconst

theorem coherentOccupationEvaluation_radial_coefficient_integrable {d : ℕ} (m : ℕ)
    (r : Fin d → ℕ) (v : E) (u : lp (fun _ : Fin d → ℕ => E) 2) :
    Integrable (fun w : Fin d → ℂ => ⟪finiteGaussianOccupationAmplitude r w • v,
      coherentOccupationEvaluation w u⟫_ℂ) (coherentRadialMeasure d m) := by
  have hm : AEStronglyMeasurable (fun w : Fin d → ℂ => coherentOccupationEvaluation w u)
      (coherentRadialMeasure d m) := AEStronglyMeasurable.mono_ac
    (withDensity_absolutelyContinuous volume _)
    (coherentOccupationEvaluation_memLp u).aestronglyMeasurable
  have hc : Continuous (fun w : Fin d → ℂ => finiteGaussianOccupationAmplitude r w • v) :=
    (continuous_finiteGaussianOccupationAmplitude r).smul continuous_const
  apply (((finiteGaussianOccupationAmplitude_radial_norm_integrable m r).mul_const ‖v‖).mul_const ‖u‖).mono'
    (hc.aestronglyMeasurable.inner (𝕜 := ℂ) hm)
  filter_upwards [] with w
  calc
    _ ≤ ‖finiteGaussianOccupationAmplitude r w • v‖ * ‖coherentOccupationEvaluation w u‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖finiteGaussianOccupationAmplitude r w • v‖ * ‖u‖ :=
      mul_le_mul_of_nonneg_left (coherentOccupationEvaluation_norm_le w u) (norm_nonneg _)
    _ = _ := by rw [norm_smul]

omit [CompleteSpace E] in
private theorem coherentRadialFiniteExpansion_norm_moment {d : ℕ} (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) (F : Finset (Fin d → ℕ)) :
    Integrable (fun w : Fin d → ℂ => ‖finiteCoherentExpansion F (fun h => u h) w‖^2)
      (coherentRadialMeasure d m) ∧
    (∫ w : Fin d → ℂ, ‖finiteCoherentExpansion F (fun h => u h) w‖^2
      ∂coherentRadialMeasure d m) =
      Real.pi^d * ∑ h ∈ F, coherentRadialOccupationFactor m h * ‖u h‖^2 := by
  have hraw := finiteCoherentExpansion_radial_moments m F (fun h => u h)
  have he : (fun w : Fin d → ℂ => coherentRadialDensity m w •
      ‖finiteCoherentExpansion F (fun h => u h) w‖^2) =
      fun w => (∑ j, ‖w j‖^2)^m * ‖finiteCoherentExpansion F (fun h => u h) w‖^2 := by
    funext w
    rfl
  constructor
  · apply (integrable_withDensity_iff_integrable_smul
      (continuous_coherentRadialDensity m).measurable).mpr
    rw [he]
    exact hraw.1
  · unfold coherentRadialMeasure
    rw [integral_withDensity_eq_integral_smul (continuous_coherentRadialDensity m).measurable,he]
    exact hraw.2

private theorem coherentRadialFiniteExpansion_cross_moment {d : ℕ} (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) (F : Finset (Fin d → ℕ)) :
    Integrable (fun w : Fin d → ℂ =>
      ⟪finiteCoherentExpansion F (fun h => u h) w,coherentOccupationEvaluation w u⟫_ℂ)
      (coherentRadialMeasure d m) ∧
    (∫ w : Fin d → ℂ,
      (⟪finiteCoherentExpansion F (fun h => u h) w,coherentOccupationEvaluation w u⟫_ℂ).re
        ∂coherentRadialMeasure d m) =
      Real.pi^d * ∑ h ∈ F, coherentRadialOccupationFactor m h * ‖u h‖^2 := by
  have he : (fun w : Fin d → ℂ =>
      ⟪finiteCoherentExpansion F (fun h => u h) w,coherentOccupationEvaluation w u⟫_ℂ) =
      fun w => ∑ h ∈ F, ⟪finiteGaussianOccupationAmplitude h w • u h,
        coherentOccupationEvaluation w u⟫_ℂ := by
    funext w
    exact sum_inner _ _ _
  have hi : Integrable (fun w : Fin d → ℂ =>
      ⟪finiteCoherentExpansion F (fun h => u h) w,coherentOccupationEvaluation w u⟫_ℂ)
      (coherentRadialMeasure d m) := by
    rw [he]
    exact integrable_finsetSum _ (fun h _ =>
      coherentOccupationEvaluation_radial_coefficient_integrable m h (u h) u)
  refine ⟨hi, ?_⟩
  rw [show (∫ w : Fin d → ℂ,
      (⟪finiteCoherentExpansion F (fun h => u h) w,coherentOccupationEvaluation w u⟫_ℂ).re
        ∂coherentRadialMeasure d m) =
      (∫ w : Fin d → ℂ,
        ⟪finiteCoherentExpansion F (fun h => u h) w,coherentOccupationEvaluation w u⟫_ℂ
          ∂coherentRadialMeasure d m).re from integral_re (𝕜 := ℂ) hi]
  rw [he,integral_finsetSum _ (fun h _ =>
    coherentOccupationEvaluation_radial_coefficient_integrable m h (u h) u)]
  simp_rw [coherentOccupationEvaluation_radial_coefficient]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
  ring

private theorem integral_bessel_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q c : X → ℝ) (hp : Integrable p μ) (hq : Integrable q μ) (hc : Integrable c μ)
    (hn : ∀ x, 0 ≤ p x-2*c x+q x) (he : (∫ x, p x ∂μ) = ∫ x, c x ∂μ) :
    (∫ x, p x ∂μ) ≤ ∫ x, q x ∂μ := by
  have hnon := integral_nonneg (μ := μ) hn
  have hadd : (∫ x, p x-2*c x+q x ∂μ) =
      (∫ x, p x-2*c x ∂μ) + ∫ x, q x ∂μ := by
    simpa only [Pi.sub_apply] using integral_add (hp.sub (hc.const_mul 2)) hq
  rw [hadd,integral_sub hp (hc.const_mul 2),integral_const_mul] at hnon
  linarith

/-- The source finite Bessel bound, obtained by integrating the nonnegative
squared distance to a finite occupation projection. -/
theorem coherentOccupationEvaluation_radial_bessel {d : ℕ} (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hI : Integrable (fun w : Fin d → ℂ => ‖coherentOccupationEvaluation w u‖^2)
      (coherentRadialMeasure d m)) (F : Finset (Fin d → ℕ)) :
    Real.pi^d * (∑ h ∈ F, coherentRadialOccupationFactor m h * ‖u h‖^2) ≤
      ∫ w : Fin d → ℂ, ‖coherentOccupationEvaluation w u‖^2 ∂coherentRadialMeasure d m := by
  have hP := coherentRadialFiniteExpansion_norm_moment m u F
  have hC := coherentRadialFiniteExpansion_cross_moment m u F
  have hCr : Integrable (fun w : Fin d → ℂ =>
      (⟪finiteCoherentExpansion F (fun h => u h) w,coherentOccupationEvaluation w u⟫_ℂ).re)
      (coherentRadialMeasure d m) := by
    simpa only [RCLike.re_eq_complex_re] using hC.1.re
  have hb := integral_bessel_bound (coherentRadialMeasure d m)
    (fun w => ‖finiteCoherentExpansion F (fun h => u h) w‖^2)
    (fun w => ‖coherentOccupationEvaluation w u‖^2)
    (fun w => (⟪finiteCoherentExpansion F (fun h => u h) w,coherentOccupationEvaluation w u⟫_ℂ).re)
    hP.1 hI hCr (fun w => by
      have hn := sq_nonneg ‖finiteCoherentExpansion F (fun h => u h) w-coherentOccupationEvaluation w u‖
      rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_eq_complex_re] at hn
      exact hn) (hP.2.trans hC.2.symm)
  rw [hP.2] at hb
  exact hb

/-- Finiteness is equivalent on the integral and occupation sides. In
particular the divergent occupation case cannot have a finite radial integral. -/
theorem coherentOccupationEvaluation_radial_integrable_iff {d : ℕ} (hd : 0 < d) (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    Integrable (fun w : Fin d → ℂ => ‖coherentOccupationEvaluation w u‖^2)
      (coherentRadialMeasure d m) ↔
      Summable (fun h => coherentRadialOccupationFactor m h * ‖u h‖^2) := by
  constructor
  · intro hI
    apply summable_of_sum_le (fun h =>
      mul_nonneg (coherentRadialOccupationFactor_pos hd m h).le (sq_nonneg _))
      (c := (∫ w : Fin d → ℂ, ‖coherentOccupationEvaluation w u‖^2
        ∂coherentRadialMeasure d m)/(Real.pi^d))
    intro F
    apply (le_div_iff₀ (pow_pos Real.pi_pos d)).mpr
    simpa only [mul_comm] using coherentOccupationEvaluation_radial_bessel m u hI F
  · intro hu
    apply (integrable_withDensity_iff_integrable_smul
      (continuous_coherentRadialDensity m).measurable).mpr
    convert (coherentOccupationEvaluation_radial_of_summable hd m u hu).1 using 1
    funext w
    rfl

/-- The full nonnegative extended radial identity, including divergent
occupation series. There is no moment-domain hypothesis. -/
theorem coherentOccupationEvaluation_radial_lintegral {d : ℕ} (hd : 0 < d) (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (∫⁻ w : Fin d → ℂ, ENNReal.ofReal (‖coherentOccupationEvaluation w u‖^2)
      ∂coherentRadialMeasure d m) =
      ENNReal.ofReal (Real.pi^d) *
        ∑' h, ENNReal.ofReal (coherentRadialOccupationFactor m h * ‖u h‖^2) := by
  have hnon (h : Fin d → ℕ) : 0 ≤ coherentRadialOccupationFactor m h * ‖u h‖^2 :=
    mul_nonneg (coherentRadialOccupationFactor_pos hd m h).le (sq_nonneg _)
  have hn : 0 ≤ᵐ[coherentRadialMeasure d m]
      (fun w : Fin d → ℂ => ‖coherentOccupationEvaluation w u‖^2) :=
    Eventually.of_forall (fun w => sq_nonneg _)
  by_cases hs : Summable (fun h => coherentRadialOccupationFactor m h * ‖u h‖^2)
  · have hI := (coherentOccupationEvaluation_radial_integrable_iff hd m u).mpr hs
    rw [← ofReal_integral_eq_lintegral_ofReal hI hn]
    have hev : (fun w : Fin d → ℂ => coherentRadialDensity m w • ‖coherentOccupationEvaluation w u‖^2) =
        fun w => (∑ j, ‖w j‖^2)^m * ‖coherentOccupationEvaluation w u‖^2 := by
      funext w
      rfl
    have he : (∫ w : Fin d → ℂ, ‖coherentOccupationEvaluation w u‖^2
        ∂coherentRadialMeasure d m) =
        Real.pi^d * ∑' h, coherentRadialOccupationFactor m h * ‖u h‖^2 := by
      unfold coherentRadialMeasure
      rw [integral_withDensity_eq_integral_smul (continuous_coherentRadialDensity m).measurable,hev]
      exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero d Real.pi_ne_zero)).mp
        (coherentOccupationEvaluation_radial_of_summable hd m u hs).2
    rw [he,ENNReal.ofReal_mul (pow_nonneg Real.pi_pos.le d),ENNReal.ofReal_tsum_of_nonneg hnon hs]
  · have htopSum : (∑' h, ENNReal.ofReal (coherentRadialOccupationFactor m h * ‖u h‖^2)) = ∞ := by
      by_contra ht
      apply hs
      simpa only [ENNReal.toReal_ofReal (hnon _)] using ENNReal.summable_toReal ht
    have htopInt : (∫⁻ w : Fin d → ℂ, ENNReal.ofReal (‖coherentOccupationEvaluation w u‖^2)
        ∂coherentRadialMeasure d m) = ∞ := by
      by_contra ht
      have hm : AEStronglyMeasurable (fun w : Fin d → ℂ => coherentOccupationEvaluation w u)
          (coherentRadialMeasure d m) := AEStronglyMeasurable.mono_ac
        (withDensity_absolutelyContinuous volume _)
        (coherentOccupationEvaluation_memLp u).aestronglyMeasurable
      have hI : Integrable (fun w : Fin d → ℂ => ‖coherentOccupationEvaluation w u‖^2)
          (coherentRadialMeasure d m) :=
        ⟨(hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr ht)⟩
      exact hs ((coherentOccupationEvaluation_radial_integrable_iff hd m u).mp hI)
    rw [htopSum,htopInt,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos Real.pi_pos d)))]

/-- Extended radial resolution in every finite dimension, including the
vacuum-only rank-zero case. -/
theorem coherentOccupationEvaluation_radial_lintegral_all {d : ℕ} (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (∫⁻ w : Fin d → ℂ, ENNReal.ofReal (‖coherentOccupationEvaluation w u‖^2)
      ∂coherentRadialMeasure d m) =
      ENNReal.ofReal (Real.pi^d) *
        ∑' h, ENNReal.ofReal (coherentRadialOccupationFactor m h * ‖u h‖^2) := by
  by_cases hd : d=0
  · subst d
    by_cases hm : m=0
    · subst m
      have hμ : coherentRadialMeasure 0 0 = volume := by
        simp only [coherentRadialMeasure,coherentRadialDensity,pow_zero]
        change (volume : Measure (Fin 0 → ℂ)).withDensity (fun _ => (1:ℝ≥0∞)) = volume
        exact withDensity_one
      have hI : Integrable (fun w : Fin 0 → ℂ => ‖coherentOccupationEvaluation w u‖^2) volume :=
        (coherentOccupationEvaluation_memLp u).integrable_norm_pow (by norm_num)
      have hsum : HasSum (fun h => ‖u h‖^2) (‖u‖^2) := by
        simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
          lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u
      rw [hμ,← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun w => sq_nonneg _))]
      have he := coherentOccupationEvaluation_resolution u
      simp only [pow_zero,inv_one,one_mul] at he
      rw [he]
      simp only [pow_zero,ENNReal.ofReal_one,coherentRadialOccupationFactor,
        Finset.range_zero,Finset.prod_empty,one_mul]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun h => sq_nonneg ‖u h‖) hsum.summable,hsum.tsum_eq]
    · have hμ : coherentRadialMeasure 0 m = 0 := by
        simp only [coherentRadialMeasure,coherentRadialDensity,Finset.univ_eq_empty,
          Finset.sum_empty,zero_pow hm]
        change (volume : Measure (Fin 0 → ℂ)).withDensity (fun _ => (0:ℝ≥0∞)) = 0
        exact withDensity_zero
      have hf (h : Fin 0 → ℕ) : coherentRadialOccupationFactor m h = 0 := by
        unfold coherentRadialOccupationFactor
        apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hm))
        simp [gaussianOccupationMass]
      simp only [hμ,lintegral_zero_measure,hf,zero_mul,ENNReal.ofReal_zero,tsum_zero,mul_zero]
  · exact coherentOccupationEvaluation_radial_lintegral (Nat.pos_of_ne_zero hd) m u

end Spatial.Analysis

end
end
