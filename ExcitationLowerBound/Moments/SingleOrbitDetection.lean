import ExcitationLowerBound.Moments.DensityPolynomialLinearity
import StrongCoupling.Spatial.Probability.DensityKernelProducts
import StrongCoupling.Spatial.Probability.TwoTestOrbitDetection

/-!
# Single Orbit Detection
-/

section

/-!
# Separation from the translation orbit by one finite-body observable

A pair of two-sided tests gives a single signed separator by centering
each at its reference mean and multiplying two independent copies.
The resulting observable has reference mean zero. Homogeneity therefore
gives the finite-measure version with no continuity estimate for powers.
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

private theorem centered_kernel_spec {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Continuous F) (hb : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (ht : ∀ (x : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => x i+q) = F x)
    (ref : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure ref] :
    ∃ G : Coordinates k → ℝ, Continuous G ∧ (∀ x, |G x| ≤ 1) ∧
      (∀ (x : Coordinates k) (q : Spatial.EuclideanSpace3), G (fun i => x i+q) = G x) ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3), IsProbabilityMeasure ν →
        densityPolynomialObservable G ν =
          densityPolynomialObservable F ν - densityPolynomialObservable F ref := by
  let a := densityPolynomialObservable F ref
  refine ⟨fun x => F x - a, hF.sub continuous_const, ?_, ?_, ?_⟩
  · intro x
    have ha : 0 ≤ a ∧ a ≤ 1 := densityPolynomialObservable_unit_bounds F hb ref
    exact abs_le.mpr ⟨by linarith only [(hb x).1, ha.2], by linarith only [(hb x).2, ha.1]⟩
  · intro x q
    exact congrArg (fun y => y - a) (ht x q)
  · intro ν hν
    have hi := densityPolynomial_kernel_integrable F hF.measurable 1
      (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2) ν
    change (∫ x, F x - a ∂Measure.pi (fun _ : Fin k => ν)) =
      densityPolynomialObservable F ν - a
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl

private theorem squared_test_sum {k l : ℕ} (F : Coordinates k → ℝ) (G : Coordinates l → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hbF : ∀ x, |F x| ≤ 1) (hbG : ∀ x, |G x| ≤ 1)
    (htF : ∀ (x : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => x i+q) = F x)
    (htG : ∀ (x : Coordinates l) (q : Spatial.EuclideanSpace3), G (fun i => x i+q) = G x) :
    ∃ H : Coordinates (k+k+(l+l)) → ℝ, Continuous H ∧ (∀ x, |H x| ≤ 1) ∧
      (∀ (x : Coordinates (k+k+(l+l))) (q : Spatial.EuclideanSpace3), H (fun i => x i+q) = H x) ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3), IsProbabilityMeasure ν →
        densityPolynomialObservable H ν =
          (1/2 : ℝ) * ((densityPolynomialObservable F ν)^2 + (densityPolynomialObservable G ν)^2) := by
  let P := densityKernelProduct (densityKernelProduct F F) (fun _ : Coordinates (l+l) => (1 : ℝ))
  let Q := densityKernelProduct (fun _ : Coordinates (k+k) => (1 : ℝ)) (densityKernelProduct G G)
  have hcP : Continuous P := densityKernelProduct_continuous _ _
    (densityKernelProduct_continuous _ _ hF hF) continuous_const
  have hcQ : Continuous Q := densityKernelProduct_continuous _ _ continuous_const
    (densityKernelProduct_continuous _ _ hG hG)
  have hbP (x) : |P x| ≤ 1 := by
    simp only [P, densityKernelProduct, mul_one, abs_mul]
    exact (mul_le_mul (hbF _) (hbF _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hbQ (x) : |Q x| ≤ 1 := by
    simp only [Q, densityKernelProduct, one_mul, abs_mul]
    exact (mul_le_mul (hbG _) (hbG _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨fun x => (1/2 : ℝ)*(P x + Q x), continuous_const.mul (hcP.add hcQ), ?_, ?_, ?_⟩
  · intro x
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
    linarith only [abs_add_le (P x) (Q x), hbP x, hbQ x]
  · intro x q
    have htP : P (fun i => x i + q) = P x := densityKernelProduct_translation_invariant _ _
      (densityKernelProduct_translation_invariant F F htF htF) (fun _ _ => rfl) x q
    have htQ : Q (fun i => x i + q) = Q x := densityKernelProduct_translation_invariant _ _
      (fun _ _ => rfl) (densityKernelProduct_translation_invariant G G htG htG) x q
    simp only [htP, htQ]
  · intro ν hν
    rw [densityPolynomialObservable_const_mul,
      densityPolynomialObservable_add P Q hcP.measurable hcQ.measurable 1 1 hbP hbQ]
    simp only [P, Q, densityPolynomialObservable_block_product, densityPolynomialObservable_one,
      probReal_univ, one_pow, mul_one, one_mul, sq]

/-- One bounded real continuous translation-invariant test of positive degree
has zero reference mean and a strictly positive gap on all probability
measures at distance greater than the prescribed radius. -/
theorem probability_orbit_detection (ref : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] (t : ℝ) (ht : 0 < t) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ F : Coordinates k → ℝ, Continuous F ∧
      (∀ x, |F x| ≤ 1) ∧
      (∀ (x : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => x i+q) = F x) ∧
      densityPolynomialObservable F ref = 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (ν : Measure Spatial.EuclideanSpace3), IsProbabilityMeasure ν →
      t < boundedLipschitzOrbitDistance ref ν →
      c ≤ densityPolynomialObservable F ν - densityPolynomialObservable F ref := by
  let s := min t 1
  have hs : 0 < s := lt_min ht zero_lt_one
  have hs2 : s < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨l, _, G, H, hG, hH, bG, bH, _, _, tG, tH, hgap⟩ :=
    twoTestOrbitDetection ref s hs hs2
  obtain ⟨g, hg, bg, tg, eg⟩ := centered_kernel_spec G hG bG tG ref
  obtain ⟨h, hh, bh, th, eh⟩ := centered_kernel_spec H hH bH tH ref
  obtain ⟨F, hF, bF, tF, eF⟩ := squared_test_sum g h hg hh bg bh tg th
  have e0 : densityPolynomialObservable F ref = 0 := by
    rw [eF ref inferInstance, eg ref inferInstance, eh ref inferInstance]
    ring
  refine ⟨_, by omega, F, hF, bF, tF, e0, (1/2 : ℝ)*(s/512)^2, by positivity, ?_⟩
  intro ν hν hdist
  have hd := hgap ν hν (lt_of_le_of_lt (min_le_left t 1) hdist)
  change s/512 ≤ max |densityPolynomialObservable G ν - densityPolynomialObservable G ref|
    |densityPolynomialObservable H ν - densityPolynomialObservable H ref| at hd
  rw [← eg ν hν, ← eh ν hν] at hd
  rw [e0, sub_zero, eF ν hν]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_max_iff.mp hd with h₁ | h₂
  · exact le_add_of_le_of_nonneg ((pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq
      (sq_abs _)) (sq_nonneg _)
  · exact le_add_of_nonneg_of_le (sq_nonneg _) ((pow_le_pow_left₀ (by positivity) h₂ 2).trans_eq
      (sq_abs _))

private theorem exists_probability_factor (μ : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real univ) :
    ∃ ν : Measure Spatial.EuclideanSpace3, IsProbabilityMeasure ν ∧
      μ = (Real.toNNReal (μ.real univ)) • ν := by
  let a := Real.toNNReal (μ.real univ)
  have hcoe : (a : ℝ) = μ.real univ := Real.coe_toNNReal _ hμ.le
  have ha : a ≠ 0 := (Real.toNNReal_pos.mpr hμ).ne'
  refine ⟨a⁻¹ • μ, ?_, ?_⟩
  · apply isProbabilityMeasure_iff_real.mpr
    rw [measureReal_nnreal_smul_apply, NNReal.coe_inv, hcoe]
    exact inv_mul_cancel₀ hμ.ne'
  · change μ = a • a⁻¹ • μ
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- A finite positive measure far from the orbit differs in mass or
in the value of a single bounded continuous invariant kernel. -/
theorem finite_measure_orbit_detection (ref : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ref]
    (hm : 0 < ref.real Set.univ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ F : Coordinates k → ℝ, Continuous F ∧
      (∀ x, |F x| ≤ 1) ∧
      (∀ (x : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => x i+q) = F x) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ (ν : Measure Spatial.EuclideanSpace3), IsFiniteMeasure ν →
      δ < boundedLipschitzOrbitDistance ref ν →
      c ≤ max |ν.real Set.univ - ref.real Set.univ|
        |densityPolynomialObservable F ν - densityPolynomialObservable F ref| := by
  let m := ref.real univ
  let t := δ / (2*m)
  have hm' : 0 < m := hm
  obtain ⟨σ, hσ, hs⟩ := exists_probability_factor ref hm
  obtain ⟨k, hk, F, hcF, hbF, htF, hz, c, hc, hgap⟩ :=
    probability_orbit_detection σ t (by unfold t; positivity)
  let η := min (m/2) (δ/2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let d := min η ((m/2)^k*c)
  refine ⟨k, hk, F, hcF, hbF, htF, d, lt_min hη (by positivity), ?_⟩
  intro ν hν hD
  by_cases hmass : η ≤ |ν.real univ - m|
  · exact le_max_of_le_left ((min_le_left _ _).trans hmass)
  have hmass' := lt_of_not_ge hmass
  have hn : m/2 ≤ ν.real univ := by
    have hn' := (abs_lt.mp (hmass'.trans_le (min_le_left _ _))).1
    linarith only [hn']
  have hν' : 0 < ν.real univ := lt_of_lt_of_le (by positivity) hn
  obtain ⟨π, hπ, hp⟩ := exists_probability_factor ν hν'
  have hdist : t < boundedLipschitzOrbitDistance σ π := by
    have hM := boundedLipschitzOrbitDistance_mass_change σ π (Real.toNNReal (ν.real univ))
      (Real.toNNReal m) (by rwa [Real.coe_toNNReal _ hm'.le])
    rw [← hs, ← hp, Real.coe_toNNReal _ hν'.le, Real.coe_toNNReal _ hm'.le] at hM
    change boundedLipschitzOrbitDistance ref ν ≤ |ν.real univ - m| +
      m * boundedLipschitzOrbitDistance σ π at hM
    have hb : |ν.real univ - m| < δ/2 := hmass'.trans_le (min_le_right _ _)
    apply (div_lt_iff₀ (by positivity : 0 < 2*m)).mpr
    linarith only [hb, hM, hD]
  have hg := hgap π hπ hdist
  rw [hz, sub_zero] at hg
  have hzero : densityPolynomialObservable F ref = 0 := by
    rw [hs, densityPolynomialObservable_smul, hz, mul_zero]
  apply le_max_of_le_right
  rw [hzero, sub_zero, hp, densityPolynomialObservable_smul, Real.coe_toNNReal _ hν'.le]
  apply le_trans _ (le_abs_self _)
  exact le_trans (min_le_right _ _) (mul_le_mul (pow_le_pow_left₀ (by positivity) hn k)
    hg hc.le (pow_nonneg hν'.le _))

end Spatial.Analysis

end
end
