module

public import StrongCoupling.Analysis.Sobolev.ProductRule
public import StrongCoupling.Analysis.Sobolev.Leibniz
public import MathPhys.Analysis.Measure.Multiplier

/-!
# Multiplication on Hᵐ(ℝ³)

The weak product rule and the binomial recurrence give the full derivative
coordinates of a product with a smooth coefficient with bounded derivatives.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open MeasureTheory Finset
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

variable {m : ℕ}

/-- Literal finite Leibniz coordinates, with natural coefficients and the bounded multiplier. -/
def productCoordinate (β : MultiIndex m) (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : Ambient m) : L²₃ :=
  ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
    boundedMultiplier (coefficientDerivative γ b)
      (contDiff_coefficientDerivative γ hb).continuous.measurable (hC γ)
      (g (β.subIndex γ))

def productAmbient (b : ℝ³ → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : Ambient m) : Ambient m :=
  WithLp.toLp 2 (fun β => productCoordinate β b hb C hC g)

/-- The first-order product rule and Pascal recurrence verify every adjacent
weak identity, which suffices for membership in the graph. -/
theorem productAmbient_mem (b : ℝ³ → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ)
    {g : Ambient m} (hg : g ∈ weakGraph m) :
    productAmbient b hb C hC g ∈ weakGraph m := by
  classical
  apply mem_weakGraph_of_adjacent_identities
  intro β j horder φ
  let H (γ δ : MultiIndex m) : L²₃ :=
    boundedMultiplier (coefficientDerivative γ b)
      (contDiff_coefficientDerivative γ hb).continuous.measurable (hC γ) (g δ)
  let L := innerSL ℂ (Test.toLp 2 φ)
  let K := innerSL ℂ (Test.toLp 2 (Test.coordinateDerivative j φ))
  have hweak (γ : {γ : MultiIndex m // γ ∈ β.lowerBox}) :
      L (H γ.val ((β.subIndex γ.val).increment j
          (MultiIndex.subIndex_increment_admissible β γ.val horder)) +
        H (γ.val.increment j (MultiIndex.increment_admissible γ.property horder))
          (β.subIndex γ.val)) = -K (H γ.val (β.subIndex γ.val)) := by
    have hcoeff : coordinateCoefficientDerivative (coefficientDerivative γ.val b) j =
        coefficientDerivative
          (γ.val.increment j (MultiIndex.increment_admissible γ.property horder)) b :=
      coordinate_coefficientDerivative (b := b) γ.val hb j
        (MultiIndex.increment_admissible γ.property horder)
    have hD : ∀ᵐ x ∂(volume : Measure ℝ³),
        ‖coordinateCoefficientDerivative (coefficientDerivative γ.val b) j x‖ ≤
          C (γ.val.increment j (MultiIndex.increment_admissible γ.property horder)) := by
      filter_upwards [hC
        (γ.val.increment j (MultiIndex.increment_admissible γ.property horder))] with x hx
      rw [congrFun hcoeff x]
      exact hx
    have hid := weak_coordinate_product_rule j (coefficientDerivative γ.val b)
      (contDiff_coefficientDerivative γ.val hb) (hC γ.val) hD
      (g (β.subIndex γ.val))
      (g ((β.subIndex γ.val).increment j
        (MultiIndex.subIndex_increment_admissible β γ.val horder)))
      (weakGraph_adjacent_identity hg (β.subIndex γ.val) j
        (MultiIndex.subIndex_increment_admissible β γ.val horder)) φ
    have hm := boundedMultiplier_congr (E := ℂ)
      (μ := (volume : Measure ℝ³))
      (ha := (contDiff_coordinateCoefficientDerivative (coefficientDerivative γ.val b)
        (contDiff_coefficientDerivative γ.val hb) j).continuous.measurable)
      (hb := (contDiff_coefficientDerivative
        (γ.val.increment j (MultiIndex.increment_admissible γ.property horder)) hb).continuous.measurable)
      (hC := hD) (hD := hC (γ.val.increment j (MultiIndex.increment_admissible γ.property horder)))
      (Filter.Eventually.of_forall (fun x => congrFun hcoeff x))
    rw [hm] at hid
    dsimp only [L, K, H]
    simp only [innerSL_apply_apply]
    exact hid
  change L (∑ γ ∈ (β.increment j horder).lowerBox,
      (β.increment j horder).chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
    -K (∑ γ ∈ β.lowerBox, β.chooseCoeff γ • H γ (β.subIndex γ))
  rw [MultiIndex.sum_chooseCoeff_increment β j horder H]
  rw [← Finset.sum_attach β.lowerBox (fun γ => β.chooseCoeff γ •
    H γ ((β.subIndex γ).increment j
      (MultiIndex.subIndex_increment_admissible β γ horder)))]
  rw [← Finset.sum_add_distrib]
  simp only [← nsmul_add]
  calc
    _ = ∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val •
        L (H γ.val ((β.subIndex γ.val).increment j
            (MultiIndex.subIndex_increment_admissible β γ.val horder)) +
          H (γ.val.increment j (MultiIndex.increment_admissible γ.property horder))
            (β.subIndex γ.val)) := by simp only [map_sum, map_nsmul]
    _ = ∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val • (-K (H γ.val (β.subIndex γ.val))) := by
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [hweak γ]
    _ = _ := by
      rw [← Finset.sum_attach β.lowerBox (fun γ => β.chooseCoeff γ • H γ (β.subIndex γ))]
      simp only [map_sum, map_nsmul]
      simp only [smul_neg, Finset.sum_neg_distrib]

/-- Multiplication by a bounded smooth coefficient, represented in the weak Sobolev space. -/
def multiply (b : ℝ³ → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : WeakSpace m) : WeakSpace m :=
  ⟨productAmbient b hb C hC g.val, productAmbient_mem b hb C hC g.property⟩

/-- Each graph coordinate is the full admitted-order Leibniz sum. -/
theorem multiply_coordinate (b : ℝ³ → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ)
    (g : WeakSpace m) (β : MultiIndex m) :
    (multiply b hb C hC g).val β =
      ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
        boundedMultiplier (coefficientDerivative γ b)
          (contDiff_coefficientDerivative γ hb).continuous.measurable (hC γ)
          (g.val (β.subIndex γ)) := rfl

/-- The zeroth graph coordinate is the coefficient multiplier. -/
theorem multiply_zeroth (b : ℝ³ → ℂ) (hb : ContDiff ℝ ∞ b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : WeakSpace m) :
    (multiply b hb C hC g).val (MultiIndex.zero m) =
      boundedMultiplier (μ := (volume : Measure ℝ³)) (C := C (MultiIndex.zero m)) b hb.continuous.measurable
        (by simpa only [coefficientDerivative_zero] using hC (MultiIndex.zero m))
        (g.val (MultiIndex.zero m)) := by
  classical
  rw [multiply_coordinate]
  simp only [MultiIndex.lowerBox_zero, Finset.sum_singleton,
    MultiIndex.chooseCoeff_self, one_nsmul, MultiIndex.subIndex_self,
    coefficientDerivative_zero]

end StrongCoupling.Analysis.Sobolev
