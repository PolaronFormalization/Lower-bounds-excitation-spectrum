import StrongCoupling.Analysis.Compactness.Partition
import StrongCoupling.Spatial.Probability.FiniteQuantizerSampling

/-!
# Detection Sampling Size
-/

section

/-! Exact finite Borel partition for arbitrary probability measures, including
atoms on cube faces. Coverage is pointwise, never volume-almost-everywhere. -/
noncomputable section
open Set Metric
open scoped BigOperators
namespace Spatial.Analysis

def samplingCubeCount (A h : ℝ) : ℕ := max 1 ⌈2*A*Real.sqrt 3/h⌉₊

theorem samplingCubeCount_pos (A h : ℝ) : 0 < samplingCubeCount A h :=
  lt_of_lt_of_le (by norm_num : 0 < (1:ℕ)) (le_max_left _ _)

theorem samplingCube_mesh_bound (A h : ℝ) (hA : 0 < A) (hh : 0 < h) :
    Real.sqrt 3*StrongCoupling.Analysis.Compactness.mesh (-A) A (samplingCubeCount A h) ≤ h := by
  have hN : 0 < (samplingCubeCount A h:ℝ) := Nat.cast_pos.mpr (samplingCubeCount_pos A h)
  have hc : 2*A*Real.sqrt 3/h ≤ (samplingCubeCount A h:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hm := (div_le_iff₀ hh).mp hc
  unfold StrongCoupling.Analysis.Compactness.mesh
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hN).mpr
  nlinarith only [hm]

theorem cubicalCell_diameter_bound (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
    (i : Fin 3 → Fin N) (x y : Spatial.EuclideanSpace3)
    (hx : x ∈ StrongCoupling.Analysis.Compactness.cell a b N i) (hy : y ∈ StrongCoupling.Analysis.Compactness.cell a b N i) :
    ‖x-y‖ ≤ Real.sqrt 3*StrongCoupling.Analysis.Compactness.mesh a b N := by
  have hh := StrongCoupling.Analysis.Compactness.mesh_pos a b N hab hN
  have hc (j : Fin 3) : |(x-y) j| ≤ StrongCoupling.Analysis.Compactness.mesh a b N := by
    have hxi := hx j
    have hyi := hy j
    change StrongCoupling.Analysis.Compactness.lowerCorner a b N i j ≤ x j ∧
      x j < StrongCoupling.Analysis.Compactness.lowerCorner a b N i j+StrongCoupling.Analysis.Compactness.mesh a b N at hxi
    change StrongCoupling.Analysis.Compactness.lowerCorner a b N i j ≤ y j ∧
      y j < StrongCoupling.Analysis.Compactness.lowerCorner a b N i j+StrongCoupling.Analysis.Compactness.mesh a b N at hyi
    change |x j-y j| ≤ StrongCoupling.Analysis.Compactness.mesh a b N
    exact abs_le.mpr ⟨by linarith only [hxi.1,hyi.2],by linarith only [hxi.2,hyi.1]⟩
  have hs : ‖x-y‖^2 ≤ 3*(StrongCoupling.Analysis.Compactness.mesh a b N)^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ)]
    calc
      _ ≤ ∑ _j : Fin 3, (StrongCoupling.Analysis.Compactness.mesh a b N)^2 := Finset.sum_le_sum (fun j _ => by
        have he : ‖(x-y) j‖ ≤ StrongCoupling.Analysis.Compactness.mesh a b N := by simpa only [Real.norm_eq_abs] using hc j
        exact pow_le_pow_left₀ (norm_nonneg _) he 2)
      _ = _ := by simp
  have hr : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 3*StrongCoupling.Analysis.Compactness.mesh a b N := mul_nonneg (Real.sqrt_nonneg _) hh.le
  nlinarith only [hs,hr,hp,norm_nonneg (x-y)]

def samplingCubeCell (A h : ℝ) : Option (Fin 3 → Fin (samplingCubeCount A h)) →
    Set Spatial.EuclideanSpace3
  | none => (ball 0 A)ᶜ
  | some i => ball 0 A ∩ StrongCoupling.Analysis.Compactness.cell (-A) A (samplingCubeCount A h) i

theorem samplingCubeCell_measurable (A h : ℝ)
    (i : Option (Fin 3 → Fin (samplingCubeCount A h))) : MeasurableSet (samplingCubeCell A h i) := by
  cases i with
  | none => exact measurableSet_ball.compl
  | some i => exact measurableSet_ball.inter (StrongCoupling.Analysis.Compactness.measurableSet_cell _ _ _ _)

theorem samplingCubeCell_exists_unique (A h : ℝ) (hA : 0 < A)
    (x : Spatial.EuclideanSpace3) : ∃! i, x ∈ samplingCubeCell A h i := by
  classical
  by_cases hx : x ∈ ball 0 A
  · have hb : ∀ j : Fin 3, x j ∈ Ico (-A) A := by
      intro j
      have hc : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      have hn : ‖x‖ < A := by simpa only [mem_ball,dist_zero_right] using hx
      have hl := (abs_le.mp hc).1
      have hu := (abs_le.mp hc).2
      exact ⟨by linarith only [hl,hn],by linarith only [hu,hn]⟩
    have hm : x ∈ ⋃ i, StrongCoupling.Analysis.Compactness.cell (-A) A (samplingCubeCount A h) i := by
      rw [StrongCoupling.Analysis.Compactness.iUnion_cell (-A) A _ (by linarith) (samplingCubeCount_pos A h)]
      exact hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    refine ⟨some i,⟨hx,hi⟩,?_⟩
    intro j hj
    cases j with
    | none => exact (hj hx).elim
    | some j =>
      congr 1
      by_contra hji
      exact Set.disjoint_left.mp (StrongCoupling.Analysis.Compactness.pairwise_disjoint_cell (-A) A _
        (by linarith) (samplingCubeCount_pos A h) hji) hj.2 hi
  · refine ⟨none,hx,?_⟩
    intro j hj
    cases j with
    | none => rfl
    | some j => exact (hx hj.1).elim

end Spatial.Analysis

end
end

section

noncomputable section
open Set Metric MeasureTheory
namespace Spatial.Analysis
open scoped Classical
private local instance (A h : ℝ) :
    MeasurableSpace (Option (Fin 3 → Fin (samplingCubeCount A h))) := ⊤
private local instance (A h : ℝ) :
    MeasurableSingletonClass (Option (Fin 3 → Fin (samplingCubeCount A h))) := by
  constructor
  intro i
  trivial

/-- A representative in each nonempty original ball/cube intersection.
Empty cells are retained with value zero, so the count is uniform. -/
def samplingCubeRepresentative (A h : ℝ)
    (i : Option (Fin 3 → Fin (samplingCubeCount A h))) : Spatial.EuclideanSpace3 :=
  match i with
  | none => 0
  | some j => if hs : (samplingCubeCell A h (some j)).Nonempty then Classical.choose hs else 0

theorem samplingCubeRepresentative_mem (A h : ℝ)
    (i : Fin 3 → Fin (samplingCubeCount A h))
    (hi : (samplingCubeCell A h (some i)).Nonempty) :
    samplingCubeRepresentative A h (some i) ∈ samplingCubeCell A h (some i) := by
  dsimp only [samplingCubeRepresentative]
  rw [dite_eq_left hi]
  exact Classical.choose_spec hi

def samplingCubeLabel (A h : ℝ) (hA : 0 < A) (x : Spatial.EuclideanSpace3) :
    Option (Fin 3 → Fin (samplingCubeCount A h)) :=
  Classical.choose (samplingCubeCell_exists_unique A h hA x)

theorem samplingCubeLabel_mem (A h : ℝ) (hA : 0 < A) (x : Spatial.EuclideanSpace3) :
    x ∈ samplingCubeCell A h (samplingCubeLabel A h hA x) :=
  (Classical.choose_spec (samplingCubeCell_exists_unique A h hA x)).1

theorem samplingCubeLabel_eq_iff (A h : ℝ) (hA : 0 < A) (x : Spatial.EuclideanSpace3)
    (i : Option (Fin 3 → Fin (samplingCubeCount A h))) :
    samplingCubeLabel A h hA x = i ↔ x ∈ samplingCubeCell A h i := by
  constructor
  · intro hi
    rw [← hi]
    exact samplingCubeLabel_mem A h hA x
  · intro hi
    exact ((Classical.choose_spec (samplingCubeCell_exists_unique A h hA x)).2 i hi).symm

theorem samplingCubeLabel_measurable (A h : ℝ) (hA : 0 < A) :
    Measurable (samplingCubeLabel A h hA) := by
  apply measurable_to_countable'
  intro i
  have he : (samplingCubeLabel A h hA) ⁻¹' {i} = samplingCubeCell A h i := by
    ext x
    exact samplingCubeLabel_eq_iff A h hA x i
  rw [he]
  exact samplingCubeCell_measurable A h i

def samplingCubeQuantizer (A h : ℝ) (hA : 0 < A) (x : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 := samplingCubeRepresentative A h (samplingCubeLabel A h hA x)

theorem samplingCubeQuantizer_measurable (A h : ℝ) (hA : 0 < A) :
    Measurable (samplingCubeQuantizer A h hA) :=
  (measurable_of_countable (samplingCubeRepresentative A h)).comp (samplingCubeLabel_measurable A h hA)

theorem samplingCubeQuantizer_range_finite (A h : ℝ) (hA : 0 < A) :
    (Set.range (samplingCubeQuantizer A h hA)).Finite :=
  (Set.finite_range (samplingCubeRepresentative A h)).subset (by
    rintro _ ⟨x,rfl⟩
    exact Set.mem_range_self _)

theorem samplingCubeQuantizer_error (A h : ℝ) (hA : 0 < A) (hh : 0 < h)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ ball 0 A) :
    dist x (samplingCubeQuantizer A h hA x) ≤ h := by
  have hm := samplingCubeLabel_mem A h hA x
  unfold samplingCubeQuantizer
  cases hl : samplingCubeLabel A h hA x with
  | none =>
    rw [hl] at hm
    exact (hm hx).elim
  | some i =>
    rw [hl] at hm
    have hr := samplingCubeRepresentative_mem A h i ⟨x,hm⟩
    have hd : dist x (samplingCubeRepresentative A h (some i)) ≤
        Real.sqrt 3*StrongCoupling.Analysis.Compactness.mesh (-A) A (samplingCubeCount A h) := by
      simpa only [dist_eq_norm] using cubicalCell_diameter_bound (-A) A _ (by linarith) (samplingCubeCount_pos A h) i
        x (samplingCubeRepresentative A h (some i)) hm.2 hr.2
    exact hd.trans (samplingCube_mesh_bound A h hA hh)

end Spatial.Analysis

end
end

section

noncomputable section
open Set Metric MeasureTheory
namespace Spatial.Analysis

def samplingTranslatedLabel (A h : ℝ) (hA : 0 < A) (q x : Spatial.EuclideanSpace3) :
    Option (Fin 3 → Fin (samplingCubeCount A h)) := samplingCubeLabel A h hA (x-q)

def samplingTranslatedQuantizer (A h : ℝ) (hA : 0 < A) (q x : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 := q+samplingCubeQuantizer A h hA (x-q)

theorem samplingTranslatedQuantizer_measurable (A h : ℝ) (hA : 0 < A)
    (q : Spatial.EuclideanSpace3) : Measurable (samplingTranslatedQuantizer A h hA q) :=
  measurable_const.add ((samplingCubeQuantizer_measurable A h hA).comp
    (measurable_id.sub measurable_const))

theorem samplingTranslatedQuantizer_range_finite (A h : ℝ) (hA : 0 < A)
    (q : Spatial.EuclideanSpace3) : (Set.range (samplingTranslatedQuantizer A h hA q)).Finite := by
  apply ((samplingCubeQuantizer_range_finite A h hA).image (fun y => q+y)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨samplingCubeQuantizer A h hA (x-q),Set.mem_range_self _,rfl⟩

theorem samplingTranslatedQuantizer_error (A h : ℝ) (hA : 0 < A) (hh : 0 < h)
    (q x : Spatial.EuclideanSpace3) (hx : x ∈ ball q A) :
    dist x (samplingTranslatedQuantizer A h hA q x) ≤ h := by
  have hx0 : x-q ∈ ball 0 A := by simpa only [mem_ball,dist_eq_norm,sub_zero] using hx
  have he := samplingCubeQuantizer_error A h hA hh (x-q) hx0
  change dist x (q+samplingCubeQuantizer A h hA (x-q)) ≤ h
  rw [dist_eq_norm] at he ⊢
  have halg : x-(q+samplingCubeQuantizer A h hA (x-q)) =
      (x-q)-samplingCubeQuantizer A h hA (x-q) := by abel
  rw [halg]
  exact he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set Metric
open scoped BigOperators
namespace Spatial.Analysis
private local instance (A h : ℝ) :
    MeasurableSpace (Option (Fin 3 → Fin (samplingCubeCount A h))) := ⊤
private local instance (A h : ℝ) :
    MeasurableSingletonClass (Option (Fin 3 → Fin (samplingCubeCount A h))) := by
  constructor
  intro i
  trivial

/-- Exact uniform empirical estimate for the original probability/product
measures. The cube count is chosen before center, measure and sample size. -/
theorem uniformEmpiricalApproximation (A h : ℝ) (hA : 0 < A) (hh : 0 < h) :
    ∃ K : ℕ, ∀ (ε : ℝ), 0 < ε → ε < 1 →
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
      (q : Spatial.EuclideanSpace3), 1-ε < ν.real (ball q A) →
      ∀ (m : ℕ), 1 ≤ m →
      Integrable (fun x : Fin m → Spatial.EuclideanSpace3 =>
        boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν) (Measure.pi (fun _ : Fin m => ν)) ∧
      (∫ x : Fin m → Spatial.EuclideanSpace3,
        boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν ∂Measure.pi (fun _ : Fin m => ν)) ≤
        2*h+4*ε+Real.sqrt (((K:ℝ)+1)/(m:ℝ)) := by
  refine ⟨(samplingCubeCount A h)^3,?_⟩
  intro ε hε0 hε1 ν hprob q hmass m hm
  let I := Option (Fin 3 → Fin (samplingCubeCount A h))
  let a : Spatial.EuclideanSpace3 → I := fun x => samplingCubeLabel A h hA (x-q)
  let r : I → Spatial.EuclideanSpace3 := fun i => q+samplingCubeRepresentative A h i
  have ha : Measurable a := (samplingCubeLabel_measurable A h hA).comp (measurable_id.sub measurable_const)
  have hb := finiteQuantizer_sampling_bound ν a ha r m hm
  let cost := fun x => min (dist x (r (a x))) 2
  have hT : Measurable (fun x => r (a x)) := (measurable_of_countable r).comp ha
  have hc : Integrable cost ν := by
    apply (integrable_const (2:ℝ)).mono' (measurable_id.dist hT |>.min measurable_const).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖min (dist x (r (a x))) 2‖ ≤ 2
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min dist_nonneg (by norm_num))]
    exact min_le_right _ _
  let outside := (ball q A)ᶜ
  have hout : MeasurableSet outside := measurableSet_ball.compl
  have hi : Integrable (sampledIndicator outside) ν :=
    (sampledIndicator_memLp ν outside hout).integrable (by norm_num)
  have hcost_point (x : Spatial.EuclideanSpace3) :
      cost x ≤ h+2*sampledIndicator outside x := by
    by_cases hx : x ∈ ball q A
    · have he := samplingTranslatedQuantizer_error A h hA hh q x hx
      have hc' : cost x ≤ h := (min_le_left _ _).trans he
      simpa [sampledIndicator,outside,hx] using hc'
    · have hc' : cost x ≤ 2 := min_le_right _ _
      have he : sampledIndicator outside x = 1 := by simp [sampledIndicator,outside,hx]
      rw [he]
      linarith only [hc',hh]
  have hcBound : (∫ x, cost x ∂ν) ≤ h+2*ν.real outside := by
    have ht := integral_mono hc ((integrable_const h).add (hi.const_mul 2)) hcost_point
    dsimp only [Pi.add_apply] at ht
    rw [integral_add (integrable_const h) (hi.const_mul 2),integral_const_mul,
      sampledIndicator_mean ν outside hout] at ht
    simpa only [integral_const,probReal_univ,one_smul] using ht
  have htail : ν.real outside < ε := by
    have hball : MeasurableSet (ball q A) := measurableSet_ball
    have he := measureReal_compl (μ := ν) hball
    rw [probReal_univ] at he
    change ν.real outside = 1-ν.real (ball q A) at he
    linarith only [he,hmass]
  have hcard : Fintype.card I = (samplingCubeCount A h)^3+1 := by
    simp [I]
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hcast : (Fintype.card I:ℝ) = ((samplingCubeCount A h:ℝ)^3)+1 := by exact_mod_cast hcard
  rw [hcast]
  change 2*(∫ x, cost x ∂ν)+_ ≤ _
  simp only [Nat.cast_pow]
  nlinarith only [hcBound,htail]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
namespace Spatial.Analysis

theorem probability_exists_large_open_ball (ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ 1-δ < ν.real (ball 0 R) := by
  have hm : Monotone (fun n : ℕ => ball (0 : Spatial.EuclideanSpace3) ((n:ℝ)+1)) := by
    intro n m hnm
    exact ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hnm)
  have hlim : Tendsto (fun n : ℕ => ν (ball (0 : Spatial.EuclideanSpace3) ((n:ℝ)+1)))
      atTop (𝓝 (1:ℝ≥0∞)) := by
    simpa only [Metric.iUnion_ball_nat_succ,measure_univ,Function.comp_def] using
      tendsto_measure_iUnion_atTop (μ := ν) hm
  have hreal : Tendsto (fun n : ℕ => ν.real (ball (0 : Spatial.EuclideanSpace3) ((n:ℝ)+1)))
      atTop (𝓝 (1:ℝ)) := by
    simpa only [Function.comp_def,Measure.real,ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (by norm_num : (1:ℝ≥0∞) ≠ ∞)).comp hlim
  have he : ∀ᶠ n : ℕ in atTop, 1-δ < ν.real (ball (0 : Spatial.EuclideanSpace3) ((n:ℝ)+1)) :=
    (tendsto_order.1 hreal).1 (1-δ) (by linarith only [hδ])
  obtain ⟨n,hn⟩ := he.exists
  exact ⟨(n:ℝ)+1,by positivity,hn⟩

def detectionSampleSize (K : ℕ) (t : ℝ) : ℕ := max 1 ⌈(64/t)^2*((K:ℝ)+1)⌉₊

theorem detectionSampleSize_pos (K : ℕ) (t : ℝ) : 1 ≤ detectionSampleSize K t := le_max_left _ _

theorem detectionSampleSize_error (K : ℕ) (t : ℝ) (ht : 0 < t) :
    Real.sqrt (((K:ℝ)+1)/(detectionSampleSize K t:ℝ)) ≤ t/64 := by
  have hm : 0 < (detectionSampleSize K t:ℝ) := Nat.cast_pos.mpr (by
    have := detectionSampleSize_pos K t
    omega)
  have hc : (64/t)^2*((K:ℝ)+1) ≤ (detectionSampleSize K t:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ hm).mpr
  have hmul := mul_le_mul_of_nonneg_left hc (sq_nonneg (t/64))
  have he : (t/64)^2*((64/t)^2*((K:ℝ)+1)) = (K:ℝ)+1 := by
    field_simp [ht.ne']

  rw [he] at hmul
  nlinarith only [hmul]

/-- One sampling order works for every measure and center in the concentrated
family, with precisely the t/16 error used by both detection tests. -/
theorem detection_sampling_order (A t : ℝ) (hA : 0 < A) (ht : 0 < t) (ht2 : t < 2) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
      (q : Spatial.EuclideanSpace3), 1-t/256 < ν.real (ball q A) →
      Integrable (fun x : Fin m → Spatial.EuclideanSpace3 =>
        boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν) (Measure.pi (fun _ : Fin m => ν)) ∧
      (∫ x : Fin m → Spatial.EuclideanSpace3,
        boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν ∂Measure.pi (fun _ : Fin m => ν)) ≤ t/16 := by
  obtain ⟨K,hK⟩ := uniformEmpiricalApproximation A (t/64) hA (by positivity)
  refine ⟨detectionSampleSize K t,detectionSampleSize_pos K t,?_⟩
  intro ν hprob q hmass
  have hb := hK (t/256) (by positivity) (by linarith only [ht2]) ν q hmass
    (detectionSampleSize K t) (detectionSampleSize_pos K t)
  refine ⟨hb.1,?_⟩
  have he := detectionSampleSize_error K t ht
  linarith only [hb.2,he]

end Spatial.Analysis

end
end
