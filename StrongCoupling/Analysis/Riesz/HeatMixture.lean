module

public import StrongCoupling.Analysis.Riesz.Kernels
public import StrongCoupling.Analysis.Riesz.HeatKernel
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Heat representation of the convolution of two Riesz kernels

Tonelli's theorem and the heat semigroup law turn the spatial convolution
into a positive double time integral. This formula holds at the origin too,
where the convolution need not be finite.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Joint measurability includes totalized zero and negative time values. -/
lemma measurable_heatKernel_joint :
    Measurable (fun p : ℝ × ℝ³ => heatKernel p.1 p.2) := by
  unfold heatKernel
  exact ((measurable_const.mul measurable_fst).pow_const (-(3 : ℝ) / 2)).mul
    ((((measurable_snd.norm.pow_const (2 : ℕ)).neg).div
      (measurable_const.mul measurable_fst)).exp)

/-- The positive-time weighted heat integrand, on the time-space product. -/
def weightedHeat (t : ℝ) (z : ℝ³) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ (-(1 : ℝ) / 2) * heatKernel t z)

lemma measurable_weightedHeat_joint :
    Measurable (fun p : ℝ × ℝ³ => weightedHeat p.1 p.2) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_fst.pow_const (-(1 : ℝ) / 2)).mul measurable_heatKernel_joint)

lemma measurable_weightedHeat_time (z : ℝ³) :
    Measurable (fun t : ℝ => weightedHeat t z) := by
  have hm : Measurable (fun t : ℝ => (t, z)) := measurable_id.prodMk measurable_const
  change Measurable ((fun p : ℝ × ℝ³ =>
    weightedHeat p.1 p.2) ∘ (fun t : ℝ => (t, z)))
  exact measurable_weightedHeat_joint.comp hm

private def heatPair (x : ℝ³) (q : ℝ × ℝ)
    (y : ℝ³) : ℝ≥0∞ :=
  weightedHeat q.1 (x - y) * weightedHeat q.2 y

private lemma measurable_heatPair (x : ℝ³) :
    Measurable (fun p : (ℝ × ℝ) × ℝ³ => heatPair x p.1 p.2) := by
  have hs : Measurable (fun p : (ℝ × ℝ) × ℝ³ => p.1.1) :=
    measurable_fst.fst
  have ht : Measurable (fun p : (ℝ × ℝ) × ℝ³ => p.1.2) :=
    measurable_fst.snd
  have hy : Measurable (fun p : (ℝ × ℝ) × ℝ³ => x - p.2) :=
    measurable_const.sub measurable_snd
  have hz : Measurable (fun p : (ℝ × ℝ) × ℝ³ => p.2) := measurable_snd
  have hm₁ : Measurable (fun p : (ℝ × ℝ) × ℝ³ => (p.1.1, x - p.2)) :=
    hs.prodMk hy
  have hm₂ : Measurable (fun p : (ℝ × ℝ) × ℝ³ => (p.1.2, p.2)) :=
    ht.prodMk hz
  have h₁ := measurable_weightedHeat_joint.comp hm₁
  have h₂ := measurable_weightedHeat_joint.comp hm₂
  change Measurable (fun p : (ℝ × ℝ) × ℝ³ =>
    weightedHeat p.1.1 (x - p.2) * weightedHeat p.1.2 p.2)
  simpa only [Function.comp_def, Pi.mul_def] using h₁.mul h₂

/-- The positive-time semigroup identity with both exact scalar weights retained. -/
lemma lintegral_weightedHeat_product {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : ℝ³) :
    (∫⁻ y, weightedHeat s (x - y) * weightedHeat t y) =
      ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) *
        ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) *
          ENNReal.ofReal (heatKernel (s + t) x) := by
  have hf : (fun y => weightedHeat s (x - y) * weightedHeat t y) =
      (fun y => (ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) *
        ENNReal.ofReal (t ^ (-(1 : ℝ) / 2))) *
          ENNReal.ofReal (heatKernel s (x - y) * heatKernel t y)) := by
    funext y
    unfold weightedHeat
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ENNReal.ofReal_mul (heatKernel_nonneg hs _)]
    ring
  rw [hf, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_product hs ht x)
    (Eventually.of_forall (fun y => mul_nonneg (heatKernel_nonneg hs _)
      (heatKernel_nonneg ht _))), integral_heatKernel_product hs ht]

/-- The exact outer heat-mixture identity holds even at the singular origin as an
extended integral. Only the two spatial singleton sets are removed in applying
heat representations. -/
theorem lintegral_rieszKernel_product_eq_heat (x : ℝ³) :
    (∫⁻ y, ENNReal.ofReal (rieszKernel (x - y)) * ENNReal.ofReal (rieszKernel y)) =
      ENNReal.ofReal (1 / Real.sqrt Real.pi) ^ (2 : ℕ) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) *
            ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) *
              ENNReal.ofReal (heatKernel (s + t) x) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / Real.sqrt Real.pi)
  have hP := measurable_heatPair x
  have hnull : ∀ᵐ y : ℝ³ ∂volume, y ≠ 0 ∧ y ≠ x := by
    have h₀ : ∀ᵐ y : ℝ³ ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simp
    have hx : ∀ᵐ y : ℝ³ ∂volume, y ≠ x := by
      rw [ae_iff]
      simp
    exact h₀.and hx
  have hrep : (∫⁻ y, ENNReal.ofReal (rieszKernel (x - y)) *
      ENNReal.ofReal (rieszKernel y)) = c ^ 2 * ∫⁻ y, ∫⁻ q, heatPair x q y ∂μ.prod μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by exact ENNReal.ofReal_ne_top))]
    apply lintegral_congr_ae
    filter_upwards [hnull] with y hy
    rw [ofReal_rieszKernel_eq_heat (sub_ne_zero.mpr (Ne.symm hy.2)),
      ofReal_rieszKernel_eq_heat hy.1]
    have h₁ : Measurable (fun s : ℝ => weightedHeat s (x - y)) :=
      measurable_weightedHeat_time (x - y)
    have h₂ : Measurable (fun t : ℝ => weightedHeat t y) :=
      measurable_weightedHeat_time y
    have hprod := lintegral_prod_mul (μ := μ) (ν := μ) h₁.aemeasurable h₂.aemeasurable
    change (c * ∫⁻ s, weightedHeat s (x - y) ∂μ) *
      (c * ∫⁻ t, weightedHeat t y ∂μ) = c ^ 2 * ∫⁻ q, heatPair x q y ∂μ.prod μ
    rw [show (∫⁻ q, heatPair x q y ∂μ.prod μ) =
      (∫⁻ s, weightedHeat s (x - y) ∂μ) * ∫⁻ t, weightedHeat t y ∂μ from hprod]
    ring
  rw [hrep]
  congr 1
  have hswap := lintegral_lintegral_swap
    (μ := (volume : Measure ℝ³)) (ν := μ.prod μ)
    (f := fun y q => heatPair x q y) (hP.comp measurable_swap).aemeasurable
  rw [hswap, lintegral_prod _ hP.lintegral_prod_right'.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact lintegral_weightedHeat_product hs ht x

end StrongCoupling.Analysis.Riesz
