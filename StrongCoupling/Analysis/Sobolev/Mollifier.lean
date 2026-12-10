module

public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.Scale
public import StrongCoupling.Analysis.Sobolev.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import StrongCoupling.Analysis.Sobolev.SmoothConvolution

/-!
# Mollification of Lᵖ functions

A normalized average of translates approximates the original class. For compact
support, the average is represented by a smooth compact test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Filter
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Sobolev

/-- The fixed radial mollifier at positive scale, as an `L¹` class. -/
def mollifierLp (ε : ℝ) (hε : 0 < ε) :
    Lp ℂ 1 (volume : Measure ℝ³) :=
  Test.toLp 1 (compactScaledMollifier ε hε)

lemma mollifierLp_ae (ε : ℝ) (hε : 0 < ε) :
    mollifierLp ε hε =ᵐ[volume] fun x => (spatialMollifier ε x : ℂ) :=
  Test.toLp_ae 1 (compactScaledMollifier ε hε)

lemma spatialMollifier_integrable (ε : ℝ) (hε : 0 < ε) :
    Integrable (spatialMollifier ε) volume :=
  (spatialMollifier_contDiff ε).continuous.integrable_of_hasCompactSupport
    (spatialMollifier_hasCompactSupport hε)

lemma mollifierLp_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ x, mollifierLp ε hε x ∂volume) = 1 := by
  calc
    (∫ x, mollifierLp ε hε x ∂volume) = ∫ x, (spatialMollifier ε x : ℂ) ∂volume :=
      integral_congr_ae (mollifierLp_ae ε hε)
    _ = 1 := compactScaledMollifier_integral ε hε

lemma mollifierLp_norm (ε : ℝ) (hε : 0 < ε) : ‖mollifierLp ε hε‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  calc
    (∫ x, ‖mollifierLp ε hε x‖ ∂volume) = ∫ x, spatialMollifier ε x ∂volume := by
      apply integral_congr_ae
      filter_upwards [mollifierLp_ae ε hε] with x hx
      rw [hx, Complex.norm_real, Real.norm_of_nonneg (spatialMollifier_nonneg hε x)]
    _ = 1 := spatialMollifier_integral hε

/-- Mollification is an integral of represented translation vectors. -/
def mollifiedLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε : ℝ) (hε : 0 < ε)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    Lp ℂ p (volume : Measure ℝ³) :=
  translationConvolution p (mollifierLp ε hε) u

lemma mollifiedLp_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε : ℝ) (hε : 0 < ε)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    ‖mollifiedLp p ε hε u‖ ≤ ‖u‖ := by
  simpa only [mollifiedLp, mollifierLp_norm, one_mul] using
    norm_translationConvolution_le p (mollifierLp ε hε) u

lemma mollifiedLp_sub_eq_integral (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    mollifiedLp p ε hε u - u =
      ∫ a, mollifierLp ε hε a • (lpTranslation p a u - u) := by
  have hi := integrable_translationConvolution p hp (mollifierLp ε hε) u
  have hc := (L1.integrable_coeFn (mollifierLp ε hε)).smul_const u
  have hmass : (∫ a, mollifierLp ε hε a • u) = u := by
    rw [integral_smul_const, mollifierLp_integral, one_smul]
  calc
    mollifiedLp p ε hε u - u =
        (∫ a, mollifierLp ε hε a • lpTranslation p a u) -
          (∫ a, mollifierLp ε hε a • u) := by rw [hmass]; rfl
    _ = ∫ a, (mollifierLp ε hε a • lpTranslation p a u - mollifierLp ε hε a • u) :=
      (integral_sub hi hc).symm
    _ = _ := by simp only [smul_sub]

/-- Positivity, unit mass, and the shrinking support turn a local translation
estimate into a quantitative mollification estimate. -/
lemma mollifiedLp_sub_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε)
    (u : Lp ℂ p (volume : Measure ℝ³)) (δ : ℝ)
    (hb : ∀ a : ℝ³, ‖a‖ ≤ ε → ‖lpTranslation p a u - u‖ ≤ δ) :
    ‖mollifiedLp p ε hε u - u‖ ≤ δ := by
  rw [mollifiedLp_sub_eq_integral p hp ε hε u]
  calc
    ‖∫ a, mollifierLp ε hε a • (lpTranslation p a u - u)‖ ≤
        ∫ a, spatialMollifier ε a * δ := by
      apply norm_integral_le_of_norm_le ((spatialMollifier_integrable ε hε).mul_const δ)
      filter_upwards [mollifierLp_ae ε hε] with a ha
      rw [norm_smul, ha, Complex.norm_real,
        Real.norm_of_nonneg (spatialMollifier_nonneg hε a)]
      by_cases hz : spatialMollifier ε a = 0
      · simp only [hz, zero_mul, le_refl]
      · have hs := spatialMollifier_support hε (subset_tsupport _ hz)
        have hn : ‖a‖ ≤ ε := by simpa only [Metric.mem_closedBall, dist_zero_right] using hs
        exact mul_le_mul_of_nonneg_left (hb a hn) (spatialMollifier_nonneg hε a)
    _ = δ := by rw [integral_mul_const, spatialMollifier_integral hε, one_mul]

/-- Approximation by the fixed radial mollifier at all sufficiently small positive scales. -/
lemma mollifiedLp_approximates (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
      ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ η → ‖mollifiedLp p ε hε u - u‖ ≤ δ := by
  intro δ hδ
  obtain ⟨η, hη, hb⟩ := lpTranslation_local_norm_sub_bound p hp u δ hδ
  refine ⟨η, hη, ?_⟩
  intro ε hε hεη
  exact mollifiedLp_sub_norm_le p hp ε hε u δ (fun a ha => hb a (ha.trans hεη))

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Set
open scoped Topology ContDiff Pointwise ENNReal
namespace StrongCoupling.Analysis.Sobolev

lemma compactMollification_support (ε : ℝ) (hε : 0 < ε)
    (v : ℝ³ → ℂ) (hvc : HasCompactSupport v) :
    tsupport (smoothConvolution (spatialMollifier ε) v) ⊆
      tsupport (spatialMollifier ε) + tsupport v := by
  apply smoothConvolution_support (spatialMollifier_hasCompactSupport hε) v
    (tsupport v) hvc.isCompact
  exact Filter.Eventually.of_forall (fun y hy => image_eq_zero_of_notMem_tsupport hy)

/-- The ordinary radius bound follows from the exact Minkowski support inclusion. -/
lemma compactMollification_support_closedBall (ε : ℝ) (hε : 0 < ε)
    (v : ℝ³ → ℂ) (hvc : HasCompactSupport v) (R : ℝ)
    (hvR : tsupport v ⊆ Metric.closedBall 0 R) :
    tsupport (smoothConvolution (spatialMollifier ε) v) ⊆ Metric.closedBall 0 (ε + R) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp (compactMollification_support ε hε v hvc hx)
  have ha' : ‖a‖ ≤ ε := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using spatialMollifier_support hε ha
  have hb' : ‖b‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hvR hb
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le a b).trans (add_le_add ha' hb')

lemma compactMollification_hasCompactSupport (ε : ℝ) (hε : 0 < ε)
    (v : ℝ³ → ℂ) (hvc : HasCompactSupport v) :
    HasCompactSupport (smoothConvolution (spatialMollifier ε) v) :=
  ((spatialMollifier_hasCompactSupport hε).isCompact.add hvc.isCompact).of_isClosed_subset
    (isClosed_tsupport _) (compactMollification_support ε hε v hvc)

/-- Smooth the compact integrable representative using the fixed radial mollifier. -/
def compactMollification (ε : ℝ) (hε : 0 < ε) (v : ℝ³ → ℂ)
    (hv : Integrable v volume) (hvc : HasCompactSupport v) : Test :=
  Test.ofFunction (smoothConvolution (spatialMollifier ε) v)
    (smoothConvolution_contDiff (spatialMollifier_contDiff ε)
      (spatialMollifier_hasCompactSupport hε) hv)
    (compactMollification_hasCompactSupport ε hε v hvc)

@[simp] lemma compactMollification_apply (ε : ℝ) (hε : 0 < ε)
    (v : ℝ³ → ℂ) (hv : Integrable v volume)
    (hvc : HasCompactSupport v) (x : ℝ³) :
    (compactMollification ε hε v hv hvc).val x =
      smoothConvolution (spatialMollifier ε) v x := rfl

/-- The vector-valued smoothing theorem supplies all derivatives. -/
lemma compactMollification_iteratedFDeriv (ε : ℝ) (hε : 0 < ε)
    (v : ℝ³ → ℂ) (hv : Integrable v volume)
    (hvc : HasCompactSupport v) (n : ℕ) (x : ℝ³)
    (h : Fin n → ℝ³) :
    iteratedFDeriv ℝ n (compactMollification ε hε v hv hvc).val x h =
      ∫ y, iteratedFDeriv ℝ n (spatialMollifier ε) (x - y) h • v y ∂volume :=
  smoothConvolution_iteratedFDeriv (spatialMollifier_contDiff ε)
    (spatialMollifier_hasCompactSupport hε) hv n x h

/-- The ordinary convolution of the canonical classes is exactly the smooth
convolution of the chosen representatives. This identity holds for the totalized integrals. -/
lemma ordinaryConvolution_mollifier_eq_smoothConvolution (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ε : ℝ) (hε : 0 < ε) (v : ℝ³ → ℂ)
    (hu : MemLp v p volume) :
    ordinaryConvolution p (mollifierLp ε hε) (hu.toLp v) =
      smoothConvolution (spatialMollifier ε) v := by
  rw [ordinaryConvolution_eq_of_ae_eq p (mollifierLp ε hε) (hu.toLp v)
    (mollifierLp_ae ε hε) hu.coeFn_toLp]
  funext x
  have hswap := convolution_mul_swap (𝕜 := ℂ)
    (μ := (volume : Measure ℝ³))
    (f := fun a => (spatialMollifier ε a : ℂ)) (g := v) (x := x)
  change (∫ a, (spatialMollifier ε a : ℂ) * v (x - a) ∂volume) =
    ∫ y, (spatialMollifier ε (x - y) : ℂ) * v y ∂volume at hswap
  calc
    (∫ a, (spatialMollifier ε a : ℂ) * v (x - a) ∂volume) =
        ∫ y, (spatialMollifier ε (x - y) : ℂ) * v y ∂volume := hswap
    _ = smoothConvolution (spatialMollifier ε) v x := by
      unfold smoothConvolution
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change (spatialMollifier ε (x - y) : ℂ) * v y = spatialMollifier ε (x - y) • v y
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl)

/-- The compact smooth representative has precisely the `Lp` class of the vector integral. -/
lemma compactMollification_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ε : ℝ) (hε : 0 < ε) (v : ℝ³ → ℂ)
    (hv : Integrable v volume) (hvc : HasCompactSupport v) (hu : MemLp v p volume) :
    Test.toLp p (compactMollification ε hε v hv hvc) =
      mollifiedLp p ε hε (hu.toLp v) := by
  apply Lp.ext
  have hrep : mollifiedLp p ε hε (hu.toLp v) =ᵐ[volume]
      smoothConvolution (spatialMollifier ε) v :=
    (translationConvolution_ae p hp (mollifierLp ε hε) (hu.toLp v)).trans
      (Filter.EventuallyEq.of_eq
        (ordinaryConvolution_mollifier_eq_smoothConvolution p ε hε v hu))
  exact (Test.toLp_ae p (compactMollification ε hε v hv hvc)).trans hrep.symm

end StrongCoupling.Analysis.Sobolev
