import StrongCoupling.Classical.Functional.Polarization
import ExcitationLowerBound.Center.Geometry.SmoothRieszDensityIdentification
import StrongCoupling.Analysis.Riesz.Kernels
import StrongCoupling.Analysis.Riesz.Polarization
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Analysis.Sobolev.DirectionalProductRule
import StrongCoupling.Analysis.Sobolev.Scale
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Coordinate Word Local Congruence
-/

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def rieszNearKernelNormMass : ℝ := ∫ z : Spatial.EuclideanSpace3, ‖rieszKernelOneNear z‖

theorem rieszNearKernelNormMass_nonneg : 0 ≤ rieszNearKernelNormMass := integral_nonneg (fun _ => norm_nonneg _)

/-- Original-kernel pointwise bound from the actual density's L-infinity and
L1 bounds; no singular convolution value is assumed to exist. -/
theorem rieszBoundedDensityConvolution_bound
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Integrable ρ volume)
    (A : ℝ) (hA : ∀ x, |ρ x| ≤ A) (y : Spatial.EuclideanSpace3) :
    ‖rieszBoundedDensityConvolution ρ y‖ ≤
      A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*(∫ x, ‖ρ x‖) := by
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integrable_comp_of_integrable hρ
  change Integrable (fun z => ρ (y-z)) volume at ht
  have hnear := integrable_rieszKernelOneNear.norm.const_mul A
  have hfar := ht.norm.const_mul (1/(2*Real.pi^2))
  have hb (z : Spatial.EuclideanSpace3) : ‖StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z)‖ ≤
      A*‖rieszKernelOneNear z‖+(1/(2*Real.pi^2))*‖ρ (y-z)‖ := by
    have hρA : ‖ρ (y-z)‖ ≤ A := by simpa only [Real.norm_eq_abs] using hA (y-z)
    calc
      _ ≤ ‖rieszKernelOneNear z*ρ (y-z)‖+‖rieszKernelOneFar z*ρ (y-z)‖ := by
        rw [rieszKernelOne_unit_split,add_mul]
        exact norm_add_le _ _
      _ = ‖rieszKernelOneNear z‖*‖ρ (y-z)‖+‖rieszKernelOneFar z‖*‖ρ (y-z)‖ := by rw [norm_mul,norm_mul]
      _ ≤ _ := add_le_add
        ((mul_le_mul_of_nonneg_left hρA (norm_nonneg _)).trans_eq (mul_comm _ _))
        (mul_le_mul_of_nonneg_right (rieszKernelOneFar_norm_bound z) (norm_nonneg _))
  have h := norm_integral_le_of_norm_le (hnear.add hfar) (Eventually.of_forall hb)
  simp only [Pi.add_apply] at h
  have he := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integral_comp
    (Homeomorph.subLeft y).measurableEmbedding (fun x => ‖ρ x‖)
  rw [integral_add hnear hfar,integral_const_mul,integral_const_mul,he] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def pekarFieldConvolutionRepresentative (y : Spatial.EuclideanSpace3) : ℝ :=
  rieszBoundedDensityConvolution pekarSmoothDensity y

theorem pekarSmoothDensity_memLp_one : MemLp pekarSmoothDensity 1 volume :=
  (StrongCoupling.Pekar.memLp_electronDensity_one StrongCoupling.Pekar.centeredMinimizer).ae_eq pekarSmoothDensity_ae.symm

theorem pekarSmoothDensity_memLp_three : MemLp pekarSmoothDensity 3 volume :=
  (StrongCoupling.Pekar.memLp_electronDensity_three StrongCoupling.Pekar.centeredMinimizer).ae_eq pekarSmoothDensity_ae.symm

theorem pekarSmoothDensity_bounded : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |pekarSmoothDensity x| ≤ A := by
  obtain ⟨A,hA,hbound⟩ := pekarSmoothDensity_word_bounded []
  refine ⟨A,hA,?_⟩
  intro x
  simpa only [StrongCoupling.Analysis.Sobolev.coordinateWordDerivative,List.map_nil,ContDiff.orderedDirectionalDerivative,Real.norm_eq_abs] using hbound x

theorem integrable_pekarFieldConvolution_integrand (y : Spatial.EuclideanSpace3) :
    Integrable (fun z => StrongCoupling.Analysis.Riesz.rieszKernel z*pekarSmoothDensity (y-z)) volume := by
  obtain ⟨A,_,hA⟩ := pekarSmoothDensity_bounded
  exact integrable_rieszBoundedDensityConvolution pekarSmoothDensity integrable_pekarSmoothDensity A hA y

/-- The ordinary real convolution agrees AE with the original chosen L2 field;
this identification uses actual compact tests and the actual dual Riesz limit. -/
theorem pekarChosenField_ae_convolution : StrongCoupling.Pekar.centeredField =ᵐ[volume]
    (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) := by
  obtain ⟨A,_,hA⟩ := pekarSmoothDensity_bounded
  have he : StrongCoupling.Analysis.Riesz.densityValue pekarSmoothDensity pekarSmoothDensity_memLp_one
      pekarSmoothDensity_memLp_three=StrongCoupling.Pekar.centeredField :=
    (rieszRealDensityValue_congr_ae pekarSmoothDensity (StrongCoupling.Pekar.electronDensity StrongCoupling.Pekar.centeredMinimizer)
      pekarSmoothDensity_memLp_one pekarSmoothDensity_memLp_three
      (StrongCoupling.Pekar.memLp_electronDensity_one StrongCoupling.Pekar.centeredMinimizer)
      (StrongCoupling.Pekar.memLp_electronDensity_three StrongCoupling.Pekar.centeredMinimizer) pekarSmoothDensity_ae).trans (StrongCoupling.Pekar.optimalField_eq_densityValue _).symm
  have h := rieszRealDensityValue_ae_convolution pekarSmoothDensity pekarSmoothDensity_contDiff
    pekarSmoothDensity_memLp_one pekarSmoothDensity_memLp_three A hA
  rw [he] at h
  exact h

theorem memLp_pekarFieldConvolutionRepresentative_complex :
    MemLp (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) 2 volume :=
  (Lp.memLp StrongCoupling.Pekar.centeredField).ae_eq pekarChosenField_ae_convolution

theorem pekarFieldConvolutionRepresentative_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |pekarFieldConvolutionRepresentative y| ≤ C := by
  obtain ⟨A,hA,hbound⟩ := pekarSmoothDensity_bounded
  let C := A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*(∫ x, ‖pekarSmoothDensity x‖)
  have hnear := rieszNearKernelNormMass_nonneg
  have hint : 0 ≤ ∫ x, ‖pekarSmoothDensity x‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C,by dsimp only [C]; exact add_nonneg (mul_nonneg hA hnear) (mul_nonneg (by positivity) hint),?_⟩
  intro y
  have hb := rieszBoundedDensityConvolution_bound pekarSmoothDensity integrable_pekarSmoothDensity A hbound y
  change ‖pekarFieldConvolutionRepresentative y‖ ≤ C at hb
  simpa only [Real.norm_eq_abs] using hb

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The source reference is the original unnormalized field density. -/
theorem pekarReferenceMeasure_eq_withDensity :
    fieldDensityMeasure StrongCoupling.Pekar.centeredField = volume.withDensity
      (fun y => ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)) := by
  rw [fieldDensityMeasure]
  apply withDensity_congr_ae
  filter_upwards [pekarChosenField_ae_convolution] with y hy
  rw [hy,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Spatial.Analysis

end
end

section

noncomputable section
open Finset
open scoped ContDiff
namespace Spatial.Analysis
variable {ι : Type*}

theorem exists_coordinateWord_family_product_exponential_bound
    (f : ι → Spatial.EuclideanSpace3 → ℂ) (g : Spatial.EuclideanSpace3 → ℂ)
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (f t) x‖ ≤ B)
    (a : ℝ) (n : ℕ)
    (hgb : ∀ w : List (Fin 3), w.length ≤ n → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w g x‖ ≤ B * Real.exp (-a * ‖x‖))
    (w : List (Fin 3)) (hw : w.length ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun y => f t y * g y) x‖ ≤ B * Real.exp (-a * ‖x‖) := by
  let p := w.count 0
  let q := w.count 1
  let r := w.count 2
  have horder : p + q + r ≤ n := (StrongCoupling.Analysis.Sobolev.coordinateWord_count_sum w).trans_le hw
  choose A hA hAb using hfb
  have hrem (i j k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative (p - i) (q - j) (r - k) g x‖ ≤ B * Real.exp (-a * ‖x‖) := by
    apply hgb
    simp only [List.length_append, List.length_replicate]
    omega
  choose B hB hBb using hrem
  let v : ℕ → ℕ → ℕ → List (Fin 3) :=
    fun i j k => List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2
  let c := fun i j k => (p.choose i : ℂ) * (q.choose j : ℂ) * (r.choose k : ℂ)
  let D := ∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
    ‖c i j k‖ * A (v i j k) * B i j k
  have hD : 0 ≤ D := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro k _
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (hA _)) (hB i j k)
  refine ⟨D, hD, ?_⟩
  intro t x
  rw [StrongCoupling.Analysis.Sobolev.coordinateWordDerivative_eq_block ((hf t).mul hg) w]
  change ‖StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative p q r (fun y => f t y * g y) x‖ ≤ D * Real.exp (-a * ‖x‖)
  rw [StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative_mul p q r ((hf t).of_le (by simp)) (hg.of_le (by simp))]
  change ‖∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
      c i j k * (StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative i j k (f t) x *
        StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative (p - i) (q - j) (r - k) g x)‖ ≤
    (∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
      ‖c i j k‖ * A (v i j k) * B i j k) * Real.exp (-a * ‖x‖)
  simp_rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ ?_
  intro i _
  refine norm_sum_le_of_le _ ?_
  intro j _
  refine norm_sum_le_of_le _ ?_
  intro k _
  rw [norm_mul, norm_mul]
  have hfa : ‖StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative i j k (f t) x‖ ≤ A (v i j k) := hAb (v i j k) t x
  have hmul := mul_le_mul hfa (hBb i j k x)
    (norm_nonneg (StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative (p - i) (q - j) (r - k) g x)) (hA _)
  have hcalc : ‖c i j k‖ *
      (‖StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative i j k (f t) x‖ *
        ‖StrongCoupling.Analysis.Sobolev.coordinateBlockDerivative (p - i) (q - j) (r - k) g x‖) ≤
      ‖c i j k‖ * A (v i j k) * B i j k * Real.exp (-a * ‖x‖) :=
    (mul_le_mul_of_nonneg_left hmul (norm_nonneg (c i j k))).trans_eq (by ring)
  simpa only [c, norm_mul, mul_assoc] using hcalc

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis
variable {ι : Type*}

theorem coordinateWordDerivative_ofReal_norm
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiff ℝ ∞ f) (w : List (Fin 3))
    (x : Spatial.EuclideanSpace3) :
    ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun y => (f y:ℂ)) x‖=‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x‖ := by
  have he : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun y => (f y:ℂ)) x=((StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x:ℝ):ℂ) := by
    convert congrFun (coordinateWordDerivative_clm Complex.ofRealCLM f hf w) x using 1 <;> rfl
  rw [he,Complex.norm_real]

theorem exists_coordinateWord_real_family_product_exponential_bound
    (f : ι → Spatial.EuclideanSpace3 → ℝ) (g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ∀ t, ContDiff ℝ ∞ (f t)) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (f t) x‖ ≤ B)
    (a : ℝ) (n : ℕ)
    (hgb : ∀ w : List (Fin 3), w.length ≤ n → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w g x‖ ≤ B*Real.exp (-a*‖x‖))
    (w : List (Fin 3)) (hw : w.length ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun y => f t y*g y) x‖ ≤ B*Real.exp (-a*‖x‖) := by
  have hfc (t : ι) : ContDiff ℝ ∞ (fun x => (f t x:ℂ)) := by
    convert Complex.ofRealCLM.contDiff.comp (hf t) using 1; rfl
  have hgc : ContDiff ℝ ∞ (fun x => (g x:ℂ)) := by
    convert Complex.ofRealCLM.contDiff.comp hg using 1; rfl
  have hfb' : ∀ v : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ t x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative v (fun y => (f t y:ℂ)) x‖ ≤ B := by
    intro v
    obtain ⟨B,hB,hBx⟩ := hfb v
    refine ⟨B,hB,?_⟩
    intro t x
    rw [coordinateWordDerivative_ofReal_norm (f t) (hf t) v x]
    exact hBx t x
  have hgb' : ∀ v : List (Fin 3), v.length ≤ n → ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative v (fun y => (g y:ℂ)) x‖ ≤ B*Real.exp (-a*‖x‖) := by
    intro v hv
    obtain ⟨B,hB,hBx⟩ := hgb v hv
    refine ⟨B,hB,?_⟩
    intro x
    rw [coordinateWordDerivative_ofReal_norm g hg v x]
    exact hBx x
  obtain ⟨B,hB,hBx⟩ := exists_coordinateWord_family_product_exponential_bound
    (fun t x => (f t x:ℂ)) (fun x => (g x:ℂ)) hfc hgc hfb' a n hgb' w hw
  refine ⟨B,hB,?_⟩
  intro t x
  have he : (fun y => (f t y:ℂ)*(g y:ℂ))=(fun y => ((f t y*g y:ℝ):ℂ)) := by
    funext y
    exact (Complex.ofReal_mul _ _).symm
  have hb := hBx t x
  rw [he,coordinateWordDerivative_ofReal_norm (fun y => f t y*g y) ((hf t).mul hg) w x] at hb
  exact hb

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_const (c : ℝ) (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun _ : Spatial.EuclideanSpace3 => c)=
      fun _ => if w=[] then c else 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun _ : Spatial.EuclideanSpace3 => c)) x (momentumAxis j))=
      fun _ => 0
    rw [ih]
    funext x
    change (fderiv ℝ (Function.const Spatial.EuclideanSpace3 (if w=[] then c else 0)) x) (momentumAxis j)=0
    rw [fderiv_const]
    rfl

theorem coordinateWordDerivative_const_norm_le (c : ℝ) (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun _ : Spatial.EuclideanSpace3 => c) x‖ ≤ ‖c‖ := by
  rw [coordinateWordDerivative_const]
  by_cases hw : w=[]
  · rw [ite_eq_left hw]
  · rw [ite_eq_right hw,norm_zero]
    exact norm_nonneg _

theorem coordinateWordDerivative_sub
    (f g : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun x => f x-g x)=fun x => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x-StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w g x := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun x => f x-g x)) x (momentumAxis j))=_
    rw [ih]
    funext x
    have hD := fderiv_sub
      (((coordinateWordDerivative_contDiff_infty f hf w).differentiable (by simp)) x)
      (((coordinateWordDerivative_contDiff_infty g hg w).differentiable (by simp)) x)
    have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L (momentumAxis j)) hD
    simp only [sub_apply] at he
    convert he using 1; rfl

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem spatialCutoff_word_uniform_ge_one (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Spatial.EuclideanSpace3,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (StrongCoupling.Analysis.Sobolev.spatialCutoff R) x‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := StrongCoupling.Analysis.Sobolev.spatialCutoff_complex_word_bound w.length
  refine ⟨C,hC,?_⟩
  intro R hR x
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hb := hbound R hpos w rfl x
  rw [coordinateWordDerivative_ofReal_norm (StrongCoupling.Analysis.Sobolev.spatialCutoff R) (StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R) w x] at hb
  have hp : (R⁻¹)^w.length ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hpos.le) ((inv_le_one₀ hpos).mpr hR)
  exact hb.trans ((mul_le_mul_of_nonneg_left hp hC).trans_eq (mul_one _))

theorem spatialCutoff_complement_word_uniform_ge_one (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Spatial.EuclideanSpace3,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun y => 1-StrongCoupling.Analysis.Sobolev.spatialCutoff R y) x‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := spatialCutoff_word_uniform_ge_one w
  refine ⟨1+C,by linarith,?_⟩
  intro R hR x
  rw [coordinateWordDerivative_sub (fun _ : Spatial.EuclideanSpace3 => (1:ℝ))
    (StrongCoupling.Analysis.Sobolev.spatialCutoff R) contDiff_const (StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R) w]
  have hc : ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun _ : Spatial.EuclideanSpace3 => (1:ℝ)) x‖ ≤ 1 := by
    simpa only [norm_one] using coordinateWordDerivative_const_norm_le (1:ℝ) w x
  exact (norm_sub_le _ _).trans (add_le_add hc (hbound R hR x))

end Spatial.Analysis

end
end

section

noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem coordinateWordDerivative_eventuallyEq
    {f g : Spatial.EuclideanSpace3 → F} {x : Spatial.EuclideanSpace3}
    (he : f =ᶠ[𝓝 x] g) (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f =ᶠ[𝓝 x] StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w g := by
  induction w with
  | nil => exact he
  | cons j w ih =>
    have hd := ih.fderiv (𝕜 := ℝ)
    exact hd.mono (fun y hy => congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] F => L (momentumAxis j)) hy)

theorem coordinateWordDerivative_congr_of_eventuallyEq
    {f g : Spatial.EuclideanSpace3 → F} {x : Spatial.EuclideanSpace3}
    (he : f =ᶠ[𝓝 x] g) (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x=StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w g x :=
  (coordinateWordDerivative_eventuallyEq he w).self_of_nhds

end Spatial.Analysis

end
end
