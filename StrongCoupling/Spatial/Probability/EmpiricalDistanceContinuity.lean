import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels

/-!
# Empirical Distance Continuity
-/

section

/-! The literal bounded--Lipschitz unit ball from the two-test construction.
Amplitude and slope share ONE budget; they are not independent unit bounds. -/
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis

structure BoundedLipschitzTest where
  toFun : Spatial.EuclideanSpace3 → ℝ
  amplitude : ℝ≥0
  slope : ℝ≥0
  budget : (amplitude:ℝ)+(slope:ℝ) ≤ 1
  value_bound : ∀ x, |toFun x| ≤ amplitude
  lipschitz : LipschitzWith slope toFun

instance : CoeFun BoundedLipschitzTest (fun _ => Spatial.EuclideanSpace3 → ℝ) := ⟨fun f => f.toFun⟩

def zeroBoundedLipschitzTest : BoundedLipschitzTest where
  toFun := fun _ => 0
  amplitude := 0
  slope := 0
  budget := by norm_num
  value_bound := by simp
  lipschitz := by intro x y; simp

instance : Nonempty BoundedLipschitzTest := ⟨zeroBoundedLipschitzTest⟩

theorem BoundedLipschitzTest.abs_le_one (f : BoundedLipschitzTest) (x : Spatial.EuclideanSpace3) :
    |f x| ≤ 1 := by
  have := f.budget
  have := f.slope.coe_nonneg
  linarith only [f.value_bound x,this,f.budget]

theorem BoundedLipschitzTest.integrable (f : BoundedLipschitzTest)
    (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν] : Integrable f ν := by
  apply (integrable_const (1:ℝ)).mono' f.lipschitz.continuous.aestronglyMeasurable
  exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using f.abs_le_one x)

theorem BoundedLipschitzTest.abs_integral_le_one (f : BoundedLipschitzTest)
    (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν] : |∫ x, f x ∂ν| ≤ 1 := by
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => f x) (C := 1) (ae_of_all _ (fun x => by
      simpa only [Real.norm_eq_abs] using f.abs_le_one x))

def boundedLipschitzDistance (ν σ : Measure Spatial.EuclideanSpace3) : ℝ :=
  sSup (Set.range (fun f : BoundedLipschitzTest => |(∫ x, f x ∂ν)-(∫ x, f x ∂σ)|))

theorem boundedLipschitzDistance_range_bdd (ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] :
    BddAbove (Set.range (fun f : BoundedLipschitzTest => |(∫ x, f x ∂ν)-(∫ x, f x ∂σ)|)) := by
  refine ⟨2,?_⟩
  rintro _ ⟨f,rfl⟩
  have ht := abs_sub (∫ x, f x ∂ν) (∫ x, f x ∂σ)
  linarith only [ht,f.abs_integral_le_one ν,f.abs_integral_le_one σ]

theorem boundedLipschitzDistance_test_le (ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] (f : BoundedLipschitzTest) :
    |(∫ x, f x ∂ν)-(∫ x, f x ∂σ)| ≤ boundedLipschitzDistance ν σ :=
  le_csSup (boundedLipschitzDistance_range_bdd ν σ) (Set.mem_range_self f)

theorem boundedLipschitzDistance_nonneg (ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] : 0 ≤ boundedLipschitzDistance ν σ :=
  (abs_nonneg _).trans (boundedLipschitzDistance_test_le ν σ zeroBoundedLipschitzTest)

theorem boundedLipschitzDistance_le_two (ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] : boundedLipschitzDistance ν σ ≤ 2 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  have ht := abs_sub (∫ x, f x ∂ν) (∫ x, f x ∂σ)
  linarith only [ht,f.abs_integral_le_one ν,f.abs_integral_le_one σ]

theorem boundedLipschitzDistance_self (ν : Measure Spatial.EuclideanSpace3) :
    boundedLipschitzDistance ν ν = 0 := by
  simp [boundedLipschitzDistance]

theorem boundedLipschitzDistance_symm (ν σ : Measure Spatial.EuclideanSpace3) :
    boundedLipschitzDistance ν σ = boundedLipschitzDistance σ ν := by
  unfold boundedLipschitzDistance
  congr 1
  have he : (fun f : BoundedLipschitzTest => |(∫ x, f x ∂ν)-(∫ x, f x ∂σ)|) =
      (fun f : BoundedLipschitzTest => |(∫ x, f x ∂σ)-(∫ x, f x ∂ν)|) :=
    funext (fun _ => abs_sub_comm _ _)
  rw [he]

theorem boundedLipschitzDistance_triangle (ν σ ρ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] :
    boundedLipschitzDistance ν ρ ≤ boundedLipschitzDistance ν σ+boundedLipschitzDistance σ ρ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  exact (abs_sub_le _ _ _).trans (add_le_add (boundedLipschitzDistance_test_le ν σ f)
    (boundedLipschitzDistance_test_le σ ρ f))

theorem boundedLipschitzDistance_reverse_triangle (ν σ ρ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ] :
    |boundedLipschitzDistance ν ρ-boundedLipschitzDistance σ ρ| ≤ boundedLipschitzDistance ν σ := by
  have h1 := boundedLipschitzDistance_triangle ν σ ρ
  have h2 := boundedLipschitzDistance_triangle σ ν ρ
  rw [boundedLipschitzDistance_symm σ ν] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

def BoundedLipschitzTest.translate (f : BoundedLipschitzTest) (q : Spatial.EuclideanSpace3) :
    BoundedLipschitzTest where
  toFun := fun x => f (x+q)
  amplitude := f.amplitude
  slope := f.slope
  budget := f.budget
  value_bound := fun x => f.value_bound (x+q)
  lipschitz := LipschitzWith.of_dist_le_mul (fun x y => by
    simpa only [dist_add_right] using f.lipschitz.dist_le_mul (x+q) (y+q))

def translatedProbabilityMeasure (q : Spatial.EuclideanSpace3)
    (ν : Measure Spatial.EuclideanSpace3) : Measure Spatial.EuclideanSpace3 :=
  Measure.map (fun x => x+q) ν

instance (q : Spatial.EuclideanSpace3) (ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (translatedProbabilityMeasure q ν) := by
  unfold translatedProbabilityMeasure
  infer_instance

theorem translatedProbabilityMeasure_zero (ν : Measure Spatial.EuclideanSpace3) :
    translatedProbabilityMeasure 0 ν = ν := by
  simp [translatedProbabilityMeasure]

theorem translatedProbabilityMeasure_comp (q r : Spatial.EuclideanSpace3)
    (ν : Measure Spatial.EuclideanSpace3) :
    translatedProbabilityMeasure q (translatedProbabilityMeasure r ν) =
      translatedProbabilityMeasure (q+r) ν := by
  unfold translatedProbabilityMeasure
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  have hr : Measurable (fun x : Spatial.EuclideanSpace3 => x+r) :=
    (continuous_id.add continuous_const).measurable
  rw [Measure.map_map hq hr]
  congr 1
  funext x
  simp only [Function.comp_apply]
  abel

theorem boundedLipschitzDistance_translate_le (ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure q σ) ≤
      boundedLipschitzDistance ν σ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  change |(∫ x, f x ∂Measure.map (fun x => x+q) ν) -
    (∫ x, f x ∂Measure.map (fun x => x+q) σ)| ≤ _
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  rw [integral_map (μ := ν) hq.aemeasurable f.lipschitz.continuous.aestronglyMeasurable,
    integral_map (μ := σ) hq.aemeasurable f.lipschitz.continuous.aestronglyMeasurable]
  exact boundedLipschitzDistance_test_le ν σ (f.translate q)

theorem boundedLipschitzDistance_translate (ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure q σ) =
      boundedLipschitzDistance ν σ := by
  apply le_antisymm (boundedLipschitzDistance_translate_le ν σ q)
  have h := boundedLipschitzDistance_translate_le (translatedProbabilityMeasure q ν)
    (translatedProbabilityMeasure q σ) (-q)
  simpa only [translatedProbabilityMeasure_comp,neg_add_cancel,translatedProbabilityMeasure_zero] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

def boundedLipschitzOrbitDistance (ref ν : Measure Spatial.EuclideanSpace3) : ℝ :=
  sInf (Set.range (fun q : Spatial.EuclideanSpace3 =>
    boundedLipschitzDistance ν (translatedProbabilityMeasure q ref)))

theorem boundedLipschitzOrbitDistance_range_bdd (ref ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] :
    BddBelow (Set.range (fun q : Spatial.EuclideanSpace3 =>
      boundedLipschitzDistance ν (translatedProbabilityMeasure q ref))) := by
  refine ⟨0,?_⟩
  rintro _ ⟨q,rfl⟩
  exact boundedLipschitzDistance_nonneg _ _

theorem boundedLipschitzOrbitDistance_le (ref ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref ν ≤ boundedLipschitzDistance ν (translatedProbabilityMeasure q ref) :=
  csInf_le (boundedLipschitzOrbitDistance_range_bdd ref ν) (Set.mem_range_self q)

theorem boundedLipschitzOrbitDistance_nonneg (ref ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] : 0 ≤ boundedLipschitzOrbitDistance ref ν := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨q,rfl⟩
  exact boundedLipschitzDistance_nonneg _ _

theorem boundedLipschitzOrbitDistance_le_two (ref ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] : boundedLipschitzOrbitDistance ref ν ≤ 2 :=
  (boundedLipschitzOrbitDistance_le ref ν 0).trans (boundedLipschitzDistance_le_two _ _)

theorem boundedLipschitzOrbitDistance_self (ref : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] : boundedLipschitzOrbitDistance ref ref = 0 := by
  apply le_antisymm _ (boundedLipschitzOrbitDistance_nonneg _ _)
  simpa only [translatedProbabilityMeasure_zero,boundedLipschitzDistance_self] using
    boundedLipschitzOrbitDistance_le ref ref 0

theorem boundedLipschitzOrbitDistance_le_add (ref ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] :
    boundedLipschitzOrbitDistance ref ν ≤ boundedLipschitzDistance ν σ+boundedLipschitzOrbitDistance ref σ := by
  have h : boundedLipschitzOrbitDistance ref ν-boundedLipschitzDistance ν σ ≤
      boundedLipschitzOrbitDistance ref σ := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q,rfl⟩
    have hi := boundedLipschitzOrbitDistance_le ref ν q
    have ht := boundedLipschitzDistance_triangle ν σ (translatedProbabilityMeasure q ref)
    linarith only [hi,ht]
  linarith only [h]

theorem boundedLipschitzOrbitDistance_lipschitz (ref ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] :
    |boundedLipschitzOrbitDistance ref ν-boundedLipschitzOrbitDistance ref σ| ≤
      boundedLipschitzDistance ν σ := by
  have h1 := boundedLipschitzOrbitDistance_le_add ref ν σ
  have h2 := boundedLipschitzOrbitDistance_le_add ref σ ν
  rw [boundedLipschitzDistance_symm σ ν] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem boundedLipschitzOrbitDistance_translate_le (ref ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref (translatedProbabilityMeasure q ν) ≤
      boundedLipschitzOrbitDistance ref ν := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨r,rfl⟩
  have hi := boundedLipschitzOrbitDistance_le ref (translatedProbabilityMeasure q ν) (q+r)
  rw [← translatedProbabilityMeasure_comp, boundedLipschitzDistance_translate] at hi
  exact hi

theorem boundedLipschitzOrbitDistance_translate (ref ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref (translatedProbabilityMeasure q ν) =
      boundedLipschitzOrbitDistance ref ν := by
  apply le_antisymm (boundedLipschitzOrbitDistance_translate_le ref ν q)
  have h := boundedLipschitzOrbitDistance_translate_le ref (translatedProbabilityMeasure q ν) (-q)
  simpa only [translatedProbabilityMeasure_comp,neg_add_cancel,translatedProbabilityMeasure_zero] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal
namespace Spatial.Analysis

/-- The original empirical measure with mass per point 1/n. -/
def normalizedEmpiricalMeasure {n : ℕ} (x : Fin n → Spatial.EuclideanSpace3) :
    Measure Spatial.EuclideanSpace3 := empiricalConfigurationMeasure ((n:ℝ≥0)⁻¹) x

instance {n : ℕ} (x : Fin n → Spatial.EuclideanSpace3) : IsFiniteMeasure (normalizedEmpiricalMeasure x) := by
  unfold normalizedEmpiricalMeasure
  infer_instance

theorem integral_normalizedEmpiricalMeasure {n : ℕ} (x : Fin n → Spatial.EuclideanSpace3)
    (f : Spatial.EuclideanSpace3 → ℝ) :
    (∫ y, f y ∂normalizedEmpiricalMeasure x) = (n:ℝ)⁻¹*∑ i, f (x i) := by
  unfold normalizedEmpiricalMeasure empiricalConfigurationMeasure
  rw [integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac,NNReal.coe_inv,NNReal.coe_natCast,NNReal.smul_def,smul_eq_mul]

theorem normalizedEmpiricalMeasure_isProbability {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → Spatial.EuclideanSpace3) : IsProbabilityMeasure (normalizedEmpiricalMeasure x) := by
  apply isProbabilityMeasure_iff_real.mpr
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := integral_normalizedEmpiricalMeasure x (fun _ => 1)
  simpa [hn0] using h

theorem BoundedLipschitzTest.point_difference_bound (f : BoundedLipschitzTest)
    (x y : Spatial.EuclideanSpace3) : |f x-f y| ≤ min (dist x y) 2 := by
  apply le_min
  · have h := f.lipschitz.dist_le_mul x y
    have hs : (f.slope:ℝ) ≤ 1 := by
      have ha := f.amplitude.coe_nonneg
      linarith only [ha,f.budget]
    have hh := mul_le_mul_of_nonneg_right hs (dist_nonneg (x := x) (y := y))
    rw [one_mul] at hh
    have h' : |f x-f y| ≤ (f.slope:ℝ)*dist x y := by simpa only [Real.dist_eq] using h
    exact h'.trans hh
  · have h := abs_sub (f x) (f y)
    linarith only [h,f.abs_le_one x,f.abs_le_one y]

theorem boundedLipschitzDistance_empirical_bound {n : ℕ} (hn : 1 ≤ n)
    (x y : Fin n → Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (normalizedEmpiricalMeasure x) (normalizedEmpiricalMeasure y) ≤
      (n:ℝ)⁻¹*∑ i, min (dist (x i) (y i)) 2 := by
  let := normalizedEmpiricalMeasure_isProbability hn x
  let := normalizedEmpiricalMeasure_isProbability hn y
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  dsimp only
  rw [integral_normalizedEmpiricalMeasure,integral_normalizedEmpiricalMeasure]
  have he : (n:ℝ)⁻¹*(∑ i, f (x i))-(n:ℝ)⁻¹*(∑ i, f (y i)) =
      (n:ℝ)⁻¹*(∑ i, (f (x i)-f (y i))) := by rw [Finset.sum_sub_distrib]; ring
  rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ =>
    f.point_difference_bound (x i) (y i)))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal
namespace Spatial.Analysis

theorem normalizedEmpiricalMeasure_permutation {n : ℕ} (x : Fin n → Spatial.EuclideanSpace3)
    (σ : Equiv.Perm (Fin n)) : normalizedEmpiricalMeasure (x ∘ σ) = normalizedEmpiricalMeasure x := by
  unfold normalizedEmpiricalMeasure empiricalConfigurationMeasure
  congr 1
  exact Equiv.sum_comp σ (fun i => Measure.dirac (x i))

theorem normalizedEmpiricalMeasure_translation {n : ℕ} (x : Fin n → Spatial.EuclideanSpace3)
    (q : Spatial.EuclideanSpace3) :
    normalizedEmpiricalMeasure (fun i => x i+q) = translatedProbabilityMeasure q (normalizedEmpiricalMeasure x) := by
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  unfold normalizedEmpiricalMeasure empiricalConfigurationMeasure translatedProbabilityMeasure
  rw [Measure.map_smul _ hq.aemeasurable,Measure.map_finset_sum' hq.aemeasurable]
  simp only [Measure.map_dirac]

theorem empirical_average_coordinate_bound {n : ℕ} (hn : 1 ≤ n)
    (x y : Fin n → Spatial.EuclideanSpace3) :
    (n:ℝ)⁻¹*∑ i, min (dist (x i) (y i)) 2 ≤ dist x y := by
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    _ ≤ (n:ℝ)⁻¹*∑ _i : Fin n, dist x y := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => (min_le_left _ _).trans (dist_le_pi_dist x y i)))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = dist x y := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_assoc,inv_mul_cancel₀ hn0,one_mul]

theorem boundedLipschitzDistance_empirical_lipschitz {n : ℕ} (hn : 1 ≤ n)
    (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν] :
    LipschitzWith 1 (fun x : Fin n → Spatial.EuclideanSpace3 =>
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let := normalizedEmpiricalMeasure_isProbability hn x
  let := normalizedEmpiricalMeasure_isProbability hn y
  have h := (boundedLipschitzDistance_reverse_triangle (normalizedEmpiricalMeasure x)
    (normalizedEmpiricalMeasure y) ν).trans ((boundedLipschitzDistance_empirical_bound hn x y).trans
      (empirical_average_coordinate_bound hn x y))
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h

theorem boundedLipschitzOrbitDistance_empirical_lipschitz {n : ℕ} (hn : 1 ≤ n)
    (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] :
    LipschitzWith 1 (fun x : Fin n → Spatial.EuclideanSpace3 =>
      boundedLipschitzOrbitDistance ref (normalizedEmpiricalMeasure x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let := normalizedEmpiricalMeasure_isProbability hn x
  let := normalizedEmpiricalMeasure_isProbability hn y
  have h := (boundedLipschitzOrbitDistance_lipschitz ref (normalizedEmpiricalMeasure x)
    (normalizedEmpiricalMeasure y)).trans ((boundedLipschitzDistance_empirical_bound hn x y).trans
      (empirical_average_coordinate_bound hn x y))
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h

theorem boundedLipschitzOrbitDistance_empirical_permutation {n : ℕ}
    (ref : Measure Spatial.EuclideanSpace3) (x : Fin n → Spatial.EuclideanSpace3)
    (σ : Equiv.Perm (Fin n)) :
    boundedLipschitzOrbitDistance ref (normalizedEmpiricalMeasure (x ∘ σ)) =
      boundedLipschitzOrbitDistance ref (normalizedEmpiricalMeasure x) := by
  rw [normalizedEmpiricalMeasure_permutation]

theorem boundedLipschitzOrbitDistance_empirical_translation {n : ℕ} (hn : 1 ≤ n)
    (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref]
    (x : Fin n → Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref (normalizedEmpiricalMeasure (fun i => x i+q)) =
      boundedLipschitzOrbitDistance ref (normalizedEmpiricalMeasure x) := by
  let := normalizedEmpiricalMeasure_isProbability hn x
  rw [normalizedEmpiricalMeasure_translation,boundedLipschitzOrbitDistance_translate]

end Spatial.Analysis

end
end
