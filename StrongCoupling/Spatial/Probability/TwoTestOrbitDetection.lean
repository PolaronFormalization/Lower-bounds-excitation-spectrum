import StrongCoupling.Spatial.Probability.DetectionSamplingSize
import StrongCoupling.Spatial.Probability.EmpiricalDistanceContinuity
import StrongCoupling.Spatial.Probability.FiniteQuantizerSampling

/-!
# Two Test Orbit Detection
-/

section

noncomputable section
open MeasureTheory Set Metric
namespace Spatial.Analysis

def pairCutoffProfile (R : ℝ) (z : Spatial.EuclideanSpace3) : ℝ :=
  min 1 (max 0 (2-‖z‖/R))
def pairDetectionKernel (R : ℝ) (x : Fin 2 → Spatial.EuclideanSpace3) : ℝ :=
  pairCutoffProfile R (x 0-x 1)

theorem pairCutoffProfile_continuous (R : ℝ) : Continuous (pairCutoffProfile R) := by
  unfold pairCutoffProfile
  fun_prop

theorem pairCutoffProfile_bounds (R : ℝ) (z : Spatial.EuclideanSpace3) :
    0 ≤ pairCutoffProfile R z ∧ pairCutoffProfile R z ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem pairCutoffProfile_one (R : ℝ) (hR : 0 < R) (z : Spatial.EuclideanSpace3)
    (hz : ‖z‖ ≤ R) : pairCutoffProfile R z = 1 := by
  apply min_eq_left
  have hd : ‖z‖/R ≤ 1 := (div_le_one hR).mpr hz
  have hm := le_max_right (0:ℝ) (2-‖z‖/R)
  linarith only [hd,hm]

theorem pairCutoffProfile_zero (R : ℝ) (hR : 0 < R) (z : Spatial.EuclideanSpace3)
    (hz : 2*R ≤ ‖z‖) : pairCutoffProfile R z = 0 := by
  have hd : 2 ≤ ‖z‖/R := (le_div_iff₀ hR).mpr hz
  unfold pairCutoffProfile
  rw [max_eq_left (by linarith only [hd])]
  norm_num

theorem pairDetectionKernel_continuous (R : ℝ) : Continuous (pairDetectionKernel R) :=
  (pairCutoffProfile_continuous R).comp ((continuous_apply 0).sub (continuous_apply 1))

theorem pairDetectionKernel_translation (R : ℝ) (q : Spatial.EuclideanSpace3)
    (x : Fin 2 → Spatial.EuclideanSpace3) :
    pairDetectionKernel R (fun i => x i+q) = pairDetectionKernel R x := by
  simp only [pairDetectionKernel,add_sub_add_right_eq_sub]

theorem pairDetectionKernel_permutation (R : ℝ) (x : Fin 2 → Spatial.EuclideanSpace3)
    (σ : Equiv.Perm (Fin 2)) : pairDetectionKernel R (x ∘ σ) = pairDetectionKernel R x := by
  have hf (i : Fin 2) : i=0 ∨ i=1 := by fin_cases i <;> simp
  rcases hf (σ 0) with h0|h0 <;> rcases hf (σ 1) with h1|h1
  · have he := σ.injective (h0.trans h1.symm)
    norm_num at he
  · simp only [pairDetectionKernel,Function.comp_apply,h0,h1]
  · simp only [pairDetectionKernel,Function.comp_apply,h0,h1,pairCutoffProfile,norm_sub_rev]
  · have he := σ.injective (h0.trans h1.symm)
    norm_num at he

def orbitDetectionKernel {m : ℕ} (ref : Measure Spatial.EuclideanSpace3) (t : ℝ)
    (x : Fin m → Spatial.EuclideanSpace3) : ℝ :=
  min 1 (boundedLipschitzOrbitDistance ref (normalizedEmpiricalMeasure x)/t)

theorem orbitDetectionKernel_continuous {m : ℕ} (hm : 1 ≤ m)
    (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] (t : ℝ) :
    Continuous (orbitDetectionKernel (m := m) ref t) :=
  continuous_const.min ((boundedLipschitzOrbitDistance_empirical_lipschitz hm ref).continuous.div_const t)

theorem orbitDetectionKernel_bounds {m : ℕ} (hm : 1 ≤ m)
    (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] (t : ℝ) (ht : 0 < t)
    (x : Fin m → Spatial.EuclideanSpace3) :
    0 ≤ orbitDetectionKernel ref t x ∧ orbitDetectionKernel ref t x ≤ 1 := by
  let := normalizedEmpiricalMeasure_isProbability hm x
  exact ⟨le_min (by norm_num) (div_nonneg (boundedLipschitzOrbitDistance_nonneg _ _) ht.le),min_le_left _ _⟩

theorem orbitDetectionKernel_permutation {m : ℕ} (ref : Measure Spatial.EuclideanSpace3)
    (t : ℝ) (x : Fin m → Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin m)) :
    orbitDetectionKernel ref t (x ∘ σ) = orbitDetectionKernel ref t x := by
  unfold orbitDetectionKernel
  rw [normalizedEmpiricalMeasure_permutation]

theorem orbitDetectionKernel_translation {m : ℕ} (hm : 1 ≤ m)
    (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref]
    (t : ℝ) (x : Fin m → Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) :
    orbitDetectionKernel ref t (fun i => x i+q) = orbitDetectionKernel ref t x := by
  unfold orbitDetectionKernel
  rw [boundedLipschitzOrbitDistance_empirical_translation hm]

theorem orbitDetectionKernel_reference_upper {m : ℕ} (hm : 1 ≤ m)
    (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] (t : ℝ) (ht : 0 < t)
    (x : Fin m → Spatial.EuclideanSpace3) :
    orbitDetectionKernel ref t x ≤ boundedLipschitzDistance (normalizedEmpiricalMeasure x) ref/t := by
  let := normalizedEmpiricalMeasure_isProbability hm x
  have hi := boundedLipschitzOrbitDistance_le ref (normalizedEmpiricalMeasure x) 0
  rw [translatedProbabilityMeasure_zero] at hi
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right hi ht.le)

theorem orbitDetectionKernel_separated_lower {m : ℕ} (hm : 1 ≤ m)
    (ref ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] [IsProbabilityMeasure ν]
    (t : ℝ) (ht : 0 < t) (hsep : t < boundedLipschitzOrbitDistance ref ν)
    (x : Fin m → Spatial.EuclideanSpace3) :
    1-boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν/t ≤ orbitDetectionKernel ref t x := by
  let := normalizedEmpiricalMeasure_isProbability hm x
  have hb := boundedLipschitzDistance_nonneg (normalizedEmpiricalMeasure x) ν
  have hd := boundedLipschitzOrbitDistance_le_add ref ν (normalizedEmpiricalMeasure x)
  rw [boundedLipschitzDistance_symm ν (normalizedEmpiricalMeasure x)] at hd
  apply le_min
  · exact sub_le_self _ (div_nonneg hb ht.le)
  · apply (le_div_iff₀ ht).mpr
    have he : (boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν/t)*t =
        boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν := div_mul_cancel₀ _ ht.ne'
    nlinarith only [hd,hsep,he]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set Metric
namespace Spatial.Analysis

private theorem pairProfile_integrable_slice (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (R : ℝ) (y : Spatial.EuclideanSpace3) : Integrable (fun x => pairCutoffProfile R (x-y)) ν := by
  have hc : Continuous (fun x : Spatial.EuclideanSpace3 => pairCutoffProfile R (x-y)) :=
    (pairCutoffProfile_continuous R).comp (continuous_id.sub continuous_const)
  apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pairCutoffProfile_bounds R (x-y)).1]
    exact (pairCutoffProfile_bounds R (x-y)).2)

private theorem pairProfile_integrable_prod (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (R : ℝ) : Integrable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      pairCutoffProfile R (p.1-p.2)) (ν.prod ν) := by
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      pairCutoffProfile R (p.1-p.2)) :=
    (pairCutoffProfile_continuous R).comp (continuous_fst.sub continuous_snd)
  apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
  exact ae_of_all _ (fun p => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pairCutoffProfile_bounds R (p.1-p.2)).1]
    exact (pairCutoffProfile_bounds R (p.1-p.2)).2)

theorem pairDetectionKernel_integral_prod (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (R : ℝ) :
    (∫ x : Fin 2 → Spatial.EuclideanSpace3, pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ν)) =
      ∫ p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3, pairCutoffProfile R (p.1-p.2) ∂ν.prod ν :=
  (measurePreserving_piFinTwo (fun _ : Fin 2 => ν)).integral_comp'
    (fun p => pairCutoffProfile R (p.1-p.2))

theorem pairDetectionKernel_reference_lower (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (R0 : ℝ) (hR0 : 0 < R0) :
    (ν.real (ball 0 R0))^2 ≤ ∫ x : Fin 2 → Spatial.EuclideanSpace3,
      pairDetectionKernel (2*R0) x ∂Measure.pi (fun _ : Fin 2 => ν) := by
  let B : Set Spatial.EuclideanSpace3 := ball 0 R0
  have hB : MeasurableSet B := measurableSet_ball
  have hi : Integrable (sampledIndicator B) ν := (sampledIndicator_memLp ν B hB).integrable (by norm_num)
  have hp (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
      sampledIndicator B p.1*sampledIndicator B p.2 ≤ pairCutoffProfile (2*R0) (p.1-p.2) := by
    by_cases hx : p.1 ∈ B
    · by_cases hy : p.2 ∈ B
      · have hn1 : ‖p.1‖ < R0 := by simpa only [B,mem_ball,dist_zero_right] using hx
        have hn2 : ‖p.2‖ < R0 := by simpa only [B,mem_ball,dist_zero_right] using hy
        have hn : ‖p.1-p.2‖ ≤ 2*R0 := by linarith only [norm_sub_le p.1 p.2,hn1,hn2]
        rw [pairCutoffProfile_one (2*R0) (by positivity) _ hn]
        simp [sampledIndicator,hx,hy]
      · rw [show sampledIndicator B p.2 = 0 by simp [sampledIndicator,hy],mul_zero]
        exact (pairCutoffProfile_bounds _ _).1
    · rw [show sampledIndicator B p.1 = 0 by simp [sampledIndicator,hx],zero_mul]
      exact (pairCutoffProfile_bounds _ _).1
  calc
    _ = (∫ x, sampledIndicator B x ∂ν)*(∫ x, sampledIndicator B x ∂ν) := by
      rw [sampledIndicator_mean ν B hB]
      ring
    _ = ∫ p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
        sampledIndicator B p.1*sampledIndicator B p.2 ∂ν.prod ν := (integral_prod_mul _ _).symm
    _ ≤ ∫ p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3,
        pairCutoffProfile (2*R0) (p.1-p.2) ∂ν.prod ν :=
      integral_mono (hi.mul_prod hi) (pairProfile_integrable_prod ν _) hp
    _ = _ := (pairDetectionKernel_integral_prod ν _).symm

theorem pairProfile_slice_le_ball (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (R : ℝ) (hR : 0 < R) (y : Spatial.EuclideanSpace3) :
    (∫ x, pairCutoffProfile R (x-y) ∂ν) ≤ ν.real (ball y (2*R)) := by
  have hB : MeasurableSet (ball y (2*R)) := measurableSet_ball
  have hi := (sampledIndicator_memLp ν (ball y (2*R)) hB).integrable (by norm_num)
  rw [← sampledIndicator_mean ν (ball y (2*R)) hB]
  apply integral_mono (pairProfile_integrable_slice ν R y) hi
  intro x
  dsimp only
  by_cases hx : x ∈ ball y (2*R)
  · simpa only [sampledIndicator,Set.indicator_of_mem hx] using (pairCutoffProfile_bounds R (x-y)).2
  · have hn : 2*R ≤ ‖x-y‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hx
    rw [pairCutoffProfile_zero R hR _ hn]
    simp [sampledIndicator,hx]

/-- A near-one pair test forces concentration in SOME ball; only integrals
of the actual continuous pair profile are used in the Fubini argument. -/
theorem pairDetectionKernel_forces_ball (ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ν]
    (R ε : ℝ) (hR : 0 < R)
    (hlarge : 1-ε < ∫ x : Fin 2 → Spatial.EuclideanSpace3,
      pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ν)) :
    ∃ q : Spatial.EuclideanSpace3, 1-ε < ν.real (ball q (2*R)) := by
  by_contra hn
  push Not at hn
  have hp := pairProfile_integrable_prod ν R
  have hi := hp.integral_prod_right
  have hb : (∫ y, (∫ x, pairCutoffProfile R (x-y) ∂ν) ∂ν) ≤ 1-ε := by
    have he := integral_mono hi (integrable_const (1-ε))
      (fun y => (pairProfile_slice_le_ball ν R hR y).trans (hn y))
    simpa only [integral_const,probReal_univ,one_smul] using he
  have he := (pairDetectionKernel_integral_prod ν R).trans
    (integral_prod_symm (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      pairCutoffProfile R (p.1-p.2)) hp)
  linarith only [he,hb,hlarge]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem orbitDetectionKernel_integrable (m : ℕ) (hm : 1 ≤ m)
    (ref ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] [IsProbabilityMeasure ν]
    (t : ℝ) (ht : 0 < t) :
    Integrable (orbitDetectionKernel (m := m) ref t) (Measure.pi (fun _ : Fin m => ν)) := by
  apply (integrable_const (1:ℝ)).mono' (orbitDetectionKernel_continuous hm ref t).aestronglyMeasurable
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (orbitDetectionKernel_bounds hm ref t ht x).1]
    exact (orbitDetectionKernel_bounds hm ref t ht x).2)

theorem orbitDetectionKernel_reference_expectation (m : ℕ) (hm : 1 ≤ m)
    (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] (t : ℝ) (ht : 0 < t)
    (hi : Integrable (fun x : Fin m → Spatial.EuclideanSpace3 =>
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ref) (Measure.pi (fun _ : Fin m => ref)))
    (hb : (∫ x : Fin m → Spatial.EuclideanSpace3,
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ref ∂Measure.pi (fun _ : Fin m => ref)) ≤ t/16) :
    (∫ x : Fin m → Spatial.EuclideanSpace3,
      orbitDetectionKernel ref t x ∂Measure.pi (fun _ : Fin m => ref)) ≤ 1/16 := by
  have he := integral_mono (orbitDetectionKernel_integrable m hm ref ref t ht) (hi.div_const t)
    (fun x => orbitDetectionKernel_reference_upper hm ref t ht x)
  have he' : (∫ x : Fin m → Spatial.EuclideanSpace3,
      orbitDetectionKernel ref t x ∂Measure.pi (fun _ : Fin m => ref)) ≤
      (∫ x : Fin m → Spatial.EuclideanSpace3,
        boundedLipschitzDistance (normalizedEmpiricalMeasure x) ref ∂Measure.pi (fun _ : Fin m => ref))/t := by
    simpa only [integral_div] using he
  exact he'.trans ((div_le_iff₀ ht).mpr (by linarith only [hb]))

theorem orbitDetectionKernel_separated_expectation (m : ℕ) (hm : 1 ≤ m)
    (ref ν : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] [IsProbabilityMeasure ν]
    (t : ℝ) (ht : 0 < t) (hsep : t < boundedLipschitzOrbitDistance ref ν)
    (hi : Integrable (fun x : Fin m → Spatial.EuclideanSpace3 =>
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν) (Measure.pi (fun _ : Fin m => ν)))
    (hb : (∫ x : Fin m → Spatial.EuclideanSpace3,
      boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν ∂Measure.pi (fun _ : Fin m => ν)) ≤ t/16) :
    15/16 ≤ (∫ x : Fin m → Spatial.EuclideanSpace3,
      orbitDetectionKernel ref t x ∂Measure.pi (fun _ : Fin m => ν)) := by
  let P := Measure.pi (fun _ : Fin m => ν)
  let β := fun x : Fin m → Spatial.EuclideanSpace3 => boundedLipschitzDistance (normalizedEmpiricalMeasure x) ν
  have hiLower : Integrable (fun x => 1-β x/t) P := (integrable_const (1:ℝ)).sub (hi.div_const t)
  have he := integral_mono hiLower (orbitDetectionKernel_integrable m hm ref ν t ht)
    (fun x => orbitDetectionKernel_separated_lower hm ref ν t ht hsep x)
  have hsplit : (∫ x, 1-β x/t ∂P) = (∫ _x : Fin m → Spatial.EuclideanSpace3, (1:ℝ) ∂P)-
      (∫ x, β x/t ∂P) := integral_sub (integrable_const (1:ℝ)) (hi.div_const t)
  rw [hsplit] at he
  simp only [integral_const,probReal_univ,one_smul,integral_div] at he
  have hb' : (∫ x, β x ∂P)/t ≤ 1/16 := (div_le_iff₀ ht).mpr (by linarith only [hb])
  linarith only [he,hb']

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set Metric
namespace Spatial.Analysis

/-- The TWO explicit finite-body tests, with the specified t/512
gap, chosen before every target probability measure. -/
theorem twoTestOrbitDetection (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref]
    (t : ℝ) (ht : 0 < t) (ht2 : t < 2) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ G : (Fin 2 → Spatial.EuclideanSpace3) → ℝ,
      ∃ H : (Fin m → Spatial.EuclideanSpace3) → ℝ,
      Continuous G ∧ Continuous H ∧
      (∀ x, 0 ≤ G x ∧ G x ≤ 1) ∧ (∀ x, 0 ≤ H x ∧ H x ≤ 1) ∧
      (∀ (x : Fin 2 → Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin 2)), G (x ∘ σ) = G x) ∧
      (∀ (x : Fin m → Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin m)), H (x ∘ σ) = H x) ∧
      (∀ (x : Fin 2 → Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3), G (fun i => x i+q) = G x) ∧
      (∀ (x : Fin m → Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3), H (fun i => x i+q) = H x) ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3), IsProbabilityMeasure ν →
      t < boundedLipschitzOrbitDistance ref ν →
      t/512 ≤ max
        |(∫ x, G x ∂Measure.pi (fun _ : Fin 2 => ν))-(∫ x, G x ∂Measure.pi (fun _ : Fin 2 => ref))|
        |(∫ x, H x ∂Measure.pi (fun _ : Fin m => ν))-(∫ x, H x ∂Measure.pi (fun _ : Fin m => ref))| := by
  obtain ⟨R0,hR0,hrefmass⟩ := probability_exists_large_open_ball ref (t/1024) (by positivity)
  let R := 2*R0
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨m,hm,hsample⟩ := detection_sampling_order (2*R) t (by positivity) ht ht2
  have hGref : 1-t/512 < (∫ x : Fin 2 → Spatial.EuclideanSpace3,
      pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ref)) := by
    have hl := pairDetectionKernel_reference_lower ref R0 hR0
    have hq : 0 < 1-t/1024 := by linarith only [ht2]
    have hsum : 0 < ref.real (ball 0 R0)+(1-t/1024) := by linarith only [hrefmass,hq]
    have hp := mul_pos (sub_pos.mpr hrefmass) hsum
    change (ref.real (ball 0 R0))^2 ≤
      (∫ x : Fin 2 → Spatial.EuclideanSpace3, pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ref)) at hl
    nlinarith only [hp,hl,sq_nonneg t]
  have hrefcluster : 1-t/256 < ref.real (ball 0 (2*R)) := by
    have hs : ball (0 : Spatial.EuclideanSpace3) R0 ⊆ ball 0 (2*R) :=
      ball_subset_ball (by dsimp only [R]; linarith only [hR0])
    have hh := measureReal_mono (μ := ref) hs
    linarith only [hrefmass,hh,ht]
  have hRefSample := hsample ref 0 hrefcluster
  have hHRef := orbitDetectionKernel_reference_expectation m hm ref t ht hRefSample.1 hRefSample.2
  refine ⟨m,hm,pairDetectionKernel R,orbitDetectionKernel ref t,
    pairDetectionKernel_continuous R,orbitDetectionKernel_continuous hm ref t,
    (fun x => pairCutoffProfile_bounds R (x 0-x 1)),orbitDetectionKernel_bounds hm ref t ht,
    (fun x σ => pairDetectionKernel_permutation R x σ),
    (fun x σ => orbitDetectionKernel_permutation ref t x σ),
    (fun x q => pairDetectionKernel_translation R q x),
    (fun x q => orbitDetectionKernel_translation hm ref t x q),?_⟩
  intro ν hprob hsep
  let := hprob
  by_cases hG : t/512 ≤ |(∫ x : Fin 2 → Spatial.EuclideanSpace3,
      pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ν))-
      (∫ x : Fin 2 → Spatial.EuclideanSpace3,
        pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ref))|
  · exact hG.trans (le_max_left _ _)
  · have hGl : 1-t/256 < (∫ x : Fin 2 → Spatial.EuclideanSpace3,
        pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ν)) := by
      have ha := le_abs_self (-(∫ x : Fin 2 → Spatial.EuclideanSpace3,
        pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ν))+
        (∫ x : Fin 2 → Spatial.EuclideanSpace3,
          pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ref)))
      have habs : |-(∫ x : Fin 2 → Spatial.EuclideanSpace3,
          pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ν))+
          (∫ x : Fin 2 → Spatial.EuclideanSpace3,
            pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ref))| =
          |(∫ x : Fin 2 → Spatial.EuclideanSpace3,
            pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ν))-
          (∫ x : Fin 2 → Spatial.EuclideanSpace3,
            pairDetectionKernel R x ∂Measure.pi (fun _ : Fin 2 => ref))| := by
        rw [neg_add_eq_sub,abs_sub_comm]
      rw [habs] at ha
      linarith only [hG,hGref,ha]
    obtain ⟨q,hq⟩ := pairDetectionKernel_forces_ball ν R (t/256) hR hGl
    have hS := hsample ν q hq
    have hH := orbitDetectionKernel_separated_expectation m hm ref ν t ht hsep hS.1 hS.2
    have ha := le_abs_self ((∫ x : Fin m → Spatial.EuclideanSpace3,
      orbitDetectionKernel ref t x ∂Measure.pi (fun _ : Fin m => ν))-
      (∫ x : Fin m → Spatial.EuclideanSpace3,
        orbitDetectionKernel ref t x ∂Measure.pi (fun _ : Fin m => ref)))
    have hgap : t/512 ≤ |(∫ x : Fin m → Spatial.EuclideanSpace3,
        orbitDetectionKernel ref t x ∂Measure.pi (fun _ : Fin m => ν))-
      (∫ x : Fin m → Spatial.EuclideanSpace3,
        orbitDetectionKernel ref t x ∂Measure.pi (fun _ : Fin m => ref))| := by
      linarith only [hH,hHRef,ha,ht2]
    exact hgap.trans (le_max_right _ _)

end Spatial.Analysis

end
end
