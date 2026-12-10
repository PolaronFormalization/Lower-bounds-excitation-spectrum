import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import StrongCoupling.Spatial.Probability.EmpiricalDistanceContinuity

/-!
# Finite Quantizer Sampling
-/

section

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators
namespace Spatial.Analysis
variable {X : Type*} [MeasurableSpace X]

def sampledIndicator (S : Set X) : X → ℝ := S.indicator (fun _ => 1)
def sampledFrequency {m : ℕ} (S : Set X) (x : Fin m → X) : ℝ :=
  (m:ℝ)⁻¹*∑ j, sampledIndicator S (x j)

theorem sampledIndicator_measurable (S : Set X) (hS : MeasurableSet S) :
    Measurable (sampledIndicator S) := measurable_const.indicator hS

theorem sampledIndicator_memLp (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) : MemLp (sampledIndicator S) 2 ν :=
  (memLp_const (1:ℝ)).indicator hS.nullMeasurableSet

theorem sampledIndicator_mean (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) : (∫ x, sampledIndicator S x ∂ν) = ν.real S := by
  simp [sampledIndicator,integral_indicator hS]

theorem sampledIndicator_variance (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) :
    variance (sampledIndicator S) ν = ν.real S*(1-ν.real S) := by
  rw [variance_eq_sub (sampledIndicator_memLp ν S hS),sampledIndicator_mean ν S hS]
  change (∫ x, (sampledIndicator S x)^2 ∂ν)-(ν.real S)^2 = ν.real S*(1-ν.real S)
  have he : (fun x => sampledIndicator S x^2) = sampledIndicator S := by
    funext x
    by_cases hx : x ∈ S <;> simp [sampledIndicator,hx]
  rw [he,sampledIndicator_mean ν S hS]
  ring

theorem sampledFrequency_measurable {m : ℕ} (S : Set X) (hS : MeasurableSet S) :
    Measurable (sampledFrequency (m := m) S) := by
  apply Measurable.const_mul
  exact Finset.measurable_sum _ (fun j _ => (sampledIndicator_measurable S hS).comp (measurable_pi_apply j))

theorem sampledFrequency_mean (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) (m : ℕ) (hm : 1 ≤ m) :
    (∫ x, sampledFrequency (m := m) S x ∂Measure.pi (fun _ : Fin m => ν)) = ν.real S := by
  have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj (j : Fin m) : Integrable (fun x : Fin m → X => sampledIndicator S (x j))
      (Measure.pi (fun _ : Fin m => ν)) :=
    ((sampledIndicator_memLp ν S hS).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m => ν) j)).integrable (by norm_num)
  have hjmean (j : Fin m) : (∫ x : Fin m → X, sampledIndicator S (x j)
      ∂Measure.pi (fun _ : Fin m => ν)) = ν.real S :=
    (integral_comp_eval (μ := fun _ : Fin m => ν) (i := j)
      (sampledIndicator_measurable S hS).aestronglyMeasurable).trans (sampledIndicator_mean ν S hS)
  have hsum : (∫ x : Fin m → X, ∑ j, sampledIndicator S (x j)
      ∂Measure.pi (fun _ : Fin m => ν)) =
      ∑ j : Fin m, ∫ x : Fin m → X, sampledIndicator S (x j) ∂Measure.pi (fun _ : Fin m => ν) :=
    integral_finsetSum Finset.univ (fun j _ => hj j)
  unfold sampledFrequency
  rw [integral_const_mul,hsum]
  simp_rw [hjmean]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hm0,one_mul]

theorem sampledFrequency_variance (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) (m : ℕ) (hm : 1 ≤ m) :
    variance (sampledFrequency (m := m) S) (Measure.pi (fun _ : Fin m => ν)) =
      ν.real S*(1-ν.real S)/(m:ℝ) := by
  have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sampledFrequency
  rw [variance_const_mul]
  have hs := variance_sum_pi (μ := fun _ : Fin m => ν)
    (X := fun _ : Fin m => sampledIndicator S) (fun _ => sampledIndicator_memLp ν S hS)
  have hs' : variance (fun x : Fin m → X => ∑ j, sampledIndicator S (x j))
      (Measure.pi (fun _ : Fin m => ν)) = ∑ _j : Fin m, variance (sampledIndicator S) ν := by
    have he : (∑ i : Fin m, fun ω : Fin m → X => sampledIndicator S (ω i)) =
        (fun ω : Fin m → X => ∑ i, sampledIndicator S (ω i)) := by
      funext ω
      simp only [Finset.sum_apply]
    rw [he] at hs
    exact hs
  rw [hs',sampledIndicator_variance ν S hS]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hm0]


theorem sampledFrequency_centered_square (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) (m : ℕ) (hm : 1 ≤ m) :
    (∫ x, (sampledFrequency (m := m) S x-ν.real S)^2 ∂Measure.pi (fun _ : Fin m => ν)) =
      ν.real S*(1-ν.real S)/(m:ℝ) := by
  have hv := sampledFrequency_variance ν S hS m hm
  rw [variance_eq_integral (sampledFrequency_measurable S hS).aemeasurable,
    sampledFrequency_mean ν S hS m hm] at hv
  exact hv

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Spatial.Analysis
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Exact integral for the actual finite-valued quantizer. -/
theorem finiteLabel_integral (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (a : Spatial.EuclideanSpace3 → I) (ha : Measurable a) (r : I → Spatial.EuclideanSpace3)
    (f : BoundedLipschitzTest) :
    (∫ x, f (r (a x)) ∂ν) = ∑ i, f (r i)*ν.real (a ⁻¹' {i}) := by
  classical
  have he : (fun x => f (r (a x))) =
      (fun x => ∑ i, f (r i)*sampledIndicator (a ⁻¹' {i}) x) := by
    funext x
    symm
    calc
      _ = f (r (a x))*sampledIndicator (a ⁻¹' {a x}) x := by
        apply Finset.sum_eq_single (a x)
        · intro i hi hne
          have hn : a x ≠ i := Ne.symm hne
          simp [sampledIndicator,hn]
        · simp
      _ = f (r (a x)) := by simp [sampledIndicator]
  rw [he,integral_finsetSum _ (fun i _ =>
    ((sampledIndicator_memLp ν (a ⁻¹' {i}) (ha (measurableSet_singleton i))).integrable
      (by norm_num)).const_mul (f (r i)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul,sampledIndicator_mean ν _ (ha (measurableSet_singleton i))]

theorem finite_weighted_difference_bound (w p q : I → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    |(∑ i, w i*p i)-(∑ i, w i*q i)| ≤ ∑ i, |p i-q i| := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i) (abs_nonneg (p i-q i))

/-- Bounded--Lipschitz distance controlled by actual quantizer errors and
finite cell-mass discrepancies. The label, points and costs are explicit. -/
theorem boundedLipschitzDistance_quantization (ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    (a : Spatial.EuclideanSpace3 → I) (ha : Measurable a) (r : I → Spatial.EuclideanSpace3) :
    boundedLipschitzDistance ν σ ≤
      (∫ x, min (dist x (r (a x))) 2 ∂ν) + (∫ x, min (dist x (r (a x))) 2 ∂σ) +
      ∑ i, |ν.real (a ⁻¹' {i})-σ.real (a ⁻¹' {i})| := by
  have hT : Measurable (fun x => r (a x)) := (measurable_of_countable r).comp ha
  let cost := fun x => min (dist x (r (a x))) 2
  have hcost (μ : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure μ] : Integrable cost μ := by
    apply (integrable_const (2:ℝ)).mono' (measurable_id.dist hT |>.min measurable_const).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖min (dist x (r (a x))) 2‖ ≤ 2
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min dist_nonneg (by norm_num))]
    exact min_le_right _ _
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  dsimp only
  have hfi (μ : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure μ] :
      Integrable (fun x => f (r (a x))) μ := by
    apply (integrable_const (1:ℝ)).mono' (f.lipschitz.continuous.measurable.comp hT).aestronglyMeasurable
    exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs,Function.comp_apply] using f.abs_le_one (r (a x)))
  have herr (μ : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure μ] :
      |(∫ x, f x ∂μ)-(∫ x, f (r (a x)) ∂μ)| ≤ ∫ x, cost x ∂μ := by
    rw [← integral_sub (f.integrable μ) (hfi μ)]
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := fun x => f x-f (r (a x))) (hcost μ)
      (ae_of_all μ (fun x => by simpa only [Real.norm_eq_abs] using f.point_difference_bound x (r (a x))))
  have hmid : |(∫ x, f (r (a x)) ∂ν)-(∫ x, f (r (a x)) ∂σ)| ≤
      ∑ i, |ν.real (a ⁻¹' {i})-σ.real (a ⁻¹' {i})| := by
    rw [finiteLabel_integral ν a ha r f,finiteLabel_integral σ a ha r f]
    exact finite_weighted_difference_bound _ _ _ (fun i => f.abs_le_one (r i))
  have h1 := abs_sub_le (∫ x, f x ∂ν) (∫ x, f (r (a x)) ∂ν) (∫ x, f x ∂σ)
  have h2 := abs_sub_le (∫ x, f (r (a x)) ∂ν) (∫ x, f (r (a x)) ∂σ) (∫ x, f x ∂σ)
  have hs := herr σ
  rw [abs_sub_comm (∫ x, f x ∂σ)] at hs
  change _ ≤ (∫ x, cost x ∂ν)+(∫ x, cost x ∂σ)+_
  linarith only [h1,h2,herr ν,hs,hmid]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Spatial.Analysis
variable {X : Type*} [MeasurableSpace X]

theorem sampledFrequency_memLp (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) (m : ℕ) :
    MemLp (sampledFrequency (m := m) S) 2 (Measure.pi (fun _ : Fin m => ν)) := by
  have hsum : MemLp (fun x : Fin m → X => ∑ j, sampledIndicator S (x j)) 2
      (Measure.pi (fun _ : Fin m => ν)) :=
    memLp_finsetSum _ (fun j _ => (sampledIndicator_memLp ν S hS).comp_measurePreserving
      (measurePreserving_eval _ j))
  exact hsum.const_mul _

theorem sampledFrequency_abs_deviation (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Set X) (hS : MeasurableSet S) (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun x => |sampledFrequency (m := m) S x-ν.real S|)
      (Measure.pi (fun _ : Fin m => ν)) ∧
    (∫ x, |sampledFrequency (m := m) S x-ν.real S| ∂Measure.pi (fun _ : Fin m => ν)) ≤
      Real.sqrt (ν.real S/(m:ℝ)) := by
  let P := Measure.pi (fun _ : Fin m => ν)
  let W := fun x : Fin m → X => |sampledFrequency S x-ν.real S|
  have hc : MemLp (fun x : Fin m → X => sampledFrequency S x-ν.real S) 2 P :=
    (sampledFrequency_memLp ν S hS m).sub (memLp_const _)
  have hW : MemLp W 2 P := by simpa only [Real.norm_eq_abs] using hc.norm
  refine ⟨hW.integrable (by norm_num),?_⟩
  have hpq : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hW' : MemLp W (ENNReal.ofReal (2:ℝ)) P := by simpa using hW
  have hOne : MemLp (fun _ : Fin m → X => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) P := memLp_const _
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all P (fun x => abs_nonneg _)) (ae_of_all P (fun _ => zero_le_one)) hW' hOne
  have hCS' : (∫ x, W x ∂P) ≤ Real.sqrt (∫ x, W x^2 ∂P) := by
    simpa only [mul_one,Real.rpow_two,one_pow,integral_const,probReal_univ,one_smul,
      Real.one_rpow,Real.sqrt_eq_rpow] using hCS
  have he : (∫ x, W x^2 ∂P) = ν.real S*(1-ν.real S)/(m:ℝ) := by
    simpa only [W,P,sq_abs] using sampledFrequency_centered_square ν S hS m hm
  rw [he] at hCS'
  refine hCS'.trans (Real.sqrt_le_sqrt ?_)
  have hp : 0 ≤ ν.real S := measureReal_nonneg
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  apply div_le_div_of_nonneg_right _ hm0.le
  nlinarith only [sq_nonneg (ν.real S)]

/-- The second, finite Cauchy--Schwarz step; one common finite partition. -/
theorem finite_partition_sqrt_sampling_bound {I : Type*} [Fintype I]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (m : ℕ) (hm : 1 ≤ m) :
    (∑ i, Real.sqrt (p i/(m:ℝ))) ≤ Real.sqrt ((Fintype.card I:ℝ)/(m:ℝ)) := by
  have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp
    (fun _ : I => div_nonneg zero_le_one hm0)
  simp_rw [Real.sqrt_div' _ hm0] at h ⊢
  simpa only [Real.sqrt_div' _ hm0,Real.sqrt_one,mul_one_div,one_mul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hsum] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem empirical_integral_expectation (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (m : ℕ) (hm : 1 ≤ m) (f : Spatial.EuclideanSpace3 → ℝ) (hf : Integrable f ν) :
    Integrable (fun x : Fin m → Spatial.EuclideanSpace3 => ∫ y, f y ∂normalizedEmpiricalMeasure x)
      (Measure.pi (fun _ : Fin m => ν)) ∧
    (∫ x : Fin m → Spatial.EuclideanSpace3, (∫ y, f y ∂normalizedEmpiricalMeasure x)
      ∂Measure.pi (fun _ : Fin m => ν)) = ∫ y, f y ∂ν := by
  have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (fun x : Fin m → Spatial.EuclideanSpace3 => ∫ y, f y ∂normalizedEmpiricalMeasure x) =
      (fun x => (m:ℝ)⁻¹*∑ j, f (x j)) := funext (fun x => integral_normalizedEmpiricalMeasure x f)
  rw [he]
  have hj (j : Fin m) : Integrable (fun x : Fin m → Spatial.EuclideanSpace3 => f (x j))
      (Measure.pi (fun _ : Fin m => ν)) := integrable_comp_eval (μ := fun _ : Fin m => ν) hf
  refine ⟨(integrable_finsetSum _ (fun j _ => hj j)).const_mul _,?_⟩
  have hsum : (∫ x : Fin m → Spatial.EuclideanSpace3, ∑ j, f (x j)
      ∂Measure.pi (fun _ : Fin m => ν)) =
      ∑ j : Fin m, ∫ x : Fin m → Spatial.EuclideanSpace3, f (x j) ∂Measure.pi (fun _ : Fin m => ν) :=
    integral_finsetSum Finset.univ (fun j _ => hj j)
  rw [integral_const_mul,hsum]
  simp_rw [integral_comp_eval (μ := fun _ : Fin m => ν) hf.aestronglyMeasurable]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hm0,one_mul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Spatial.Analysis
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem finiteLabel_mass_sum (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (a : Spatial.EuclideanSpace3 → I) (ha : Measurable a) (r : I → Spatial.EuclideanSpace3) :
    (∑ i, ν.real (a ⁻¹' {i})) = 1 := by
  let oneTest : BoundedLipschitzTest := {
    toFun := fun _ => 1
    amplitude := 1
    slope := 0
    budget := by norm_num
    value_bound := by simp
    lipschitz := by intro x y; simp }
  have he := finiteLabel_integral ν a ha r oneTest
  simpa [oneTest] using he.symm

theorem empirical_cell_mass_eq_frequency (m : ℕ) (hm : 1 ≤ m)
    (x : Fin m → Spatial.EuclideanSpace3) (S : Set Spatial.EuclideanSpace3) (hS : MeasurableSet S) :
    (normalizedEmpiricalMeasure x).real S = sampledFrequency S x := by
  let := normalizedEmpiricalMeasure_isProbability hm x
  have he := sampledIndicator_mean (normalizedEmpiricalMeasure x) S hS
  rw [integral_normalizedEmpiricalMeasure] at he
  exact he.symm

/-- Quantization and the actual finite-product indicator fluctuations give
sampling error sqrt(card I / m). No variance or partition premise is assumed. -/
theorem finiteQuantizer_sampling_bound (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (a : Spatial.EuclideanSpace3 → I) (ha : Measurable a) (r : I → Spatial.EuclideanSpace3)
    (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun x : Fin m → Spatial.EuclideanSpace3 =>
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν) (Measure.pi (fun _ : Fin m => ν)) ∧
    (∫ x : Fin m → Spatial.EuclideanSpace3,
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν ∂Measure.pi (fun _ : Fin m => ν)) ≤
      2*(∫ x, min (dist x (r (a x))) 2 ∂ν)+Real.sqrt ((Fintype.card I:ℝ)/(m:ℝ)) := by
  let P := Measure.pi (fun _ : Fin m => ν)
  let cost := fun x => min (dist x (r (a x))) 2
  have hT : Measurable (fun x => r (a x)) := (measurable_of_countable r).comp ha
  have hcost : Integrable cost ν := by
    apply (integrable_const (2:ℝ)).mono' (measurable_id.dist hT |>.min measurable_const).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖min (dist x (r (a x))) 2‖ ≤ 2
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min dist_nonneg (by norm_num))]
    exact min_le_right _ _
  have hE := empirical_integral_expectation ν m hm cost hcost
  have hiBeta : Integrable (fun x : Fin m → Spatial.EuclideanSpace3 =>
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν) P := by
    apply (integrable_const (2:ℝ)).mono'
      (boundedLipschitzDistance_empirical_lipschitz hm ν).continuous.aestronglyMeasurable
    apply ae_of_all
    intro x
    let := normalizedEmpiricalMeasure_isProbability hm x
    rw [Real.norm_eq_abs,abs_of_nonneg (boundedLipschitzDistance_nonneg _ _)]
    exact boundedLipschitzDistance_le_two _ _
  have hdev (i : I) := sampledFrequency_abs_deviation ν (a ⁻¹' {i})
    (ha (measurableSet_singleton i)) m hm
  let dev := fun (i : I) (x : Fin m → Spatial.EuclideanSpace3) =>
    |sampledFrequency (a ⁻¹' {i}) x-ν.real (a ⁻¹' {i})|
  have hiDev : Integrable (fun x => ∑ i, dev i x) P :=
    integrable_finsetSum _ (fun i _ => (hdev i).1)
  have hbar : Integrable (fun x => (∫ y, cost y ∂normalizedEmpiricalMeasure x)+
      (∫ y, cost y ∂ν)+(∑ i, dev i x)) P :=
    (hE.1.add (integrable_const _)).add hiDev
  have hpoint (x : Fin m → Spatial.EuclideanSpace3) :
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν ≤
      (∫ y, cost y ∂normalizedEmpiricalMeasure x)+(∫ y, cost y ∂ν)+(∑ i, dev i x) := by
    let := normalizedEmpiricalMeasure_isProbability hm x
    have he := boundedLipschitzDistance_quantization (normalizedEmpiricalMeasure x) ν a ha r
    have hmass (i : I) : (normalizedEmpiricalMeasure x).real (a ⁻¹' {i}) =
        sampledFrequency (a ⁻¹' {i}) x :=
      empirical_cell_mass_eq_frequency m hm x _ (ha (measurableSet_singleton i))
    simp_rw [hmass] at he
    exact he
  refine ⟨hiBeta,?_⟩
  have hsum : (∑ i, ∫ x, dev i x ∂P) ≤ Real.sqrt ((Fintype.card I:ℝ)/(m:ℝ)) := by
    apply (Finset.sum_le_sum (fun i _ => (hdev i).2)).trans
    exact finite_partition_sqrt_sampling_bound (fun i => ν.real (a ⁻¹' {i}))
      (fun _ => measureReal_nonneg) (finiteLabel_mass_sum ν a ha r) m hm
  calc
    _ ≤ ∫ x, (∫ y, cost y ∂normalizedEmpiricalMeasure x)+(∫ y, cost y ∂ν)+(∑ i, dev i x) ∂P :=
      integral_mono hiBeta hbar hpoint
    _ = 2*(∫ y, cost y ∂ν)+(∑ i, ∫ x, dev i x ∂P) := by
      have hiFirst : Integrable (fun x : Fin m → Spatial.EuclideanSpace3 =>
          (∫ y, cost y ∂normalizedEmpiricalMeasure x)+(∫ y, cost y ∂ν)) P :=
        hE.1.add (integrable_const _)
      have e1 : (∫ x, (∫ y, cost y ∂normalizedEmpiricalMeasure x)+(∫ y, cost y ∂ν)+(∑ i, dev i x) ∂P) =
          (∫ x, (∫ y, cost y ∂normalizedEmpiricalMeasure x)+(∫ y, cost y ∂ν) ∂P)+(∫ x, ∑ i, dev i x ∂P) :=
        integral_add hiFirst hiDev
      have e2 : (∫ x : Fin m → Spatial.EuclideanSpace3,
          (∫ y, cost y ∂normalizedEmpiricalMeasure x)+(∫ y, cost y ∂ν) ∂P) =
          (∫ x, (∫ y, cost y ∂normalizedEmpiricalMeasure x) ∂P)+(∫ _x : Fin m → Spatial.EuclideanSpace3, (∫ y, cost y ∂ν) ∂P) :=
        integral_add hE.1 (integrable_const _)
      rw [e1,e2,hE.2,integral_finsetSum _ (fun i _ => (hdev i).1)]
      simp only [integral_const,probReal_univ,one_smul]
      ring
    _ ≤ _ := add_le_add (le_refl _) hsum

end Spatial.Analysis

end
end
