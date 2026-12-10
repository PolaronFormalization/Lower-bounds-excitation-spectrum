module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import StrongCoupling.Analysis.Sobolev

/-!
# Coordinate derivatives and multiplier continuity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- Finite-coordinate assembly of a scalar derivative in the Hᵐ norm. -/
theorem sobolev_hasDerivAt_of_coordinates {m : ℕ}
    (f : ℝ → WeakSpace m) (d : WeakSpace m) (a : ℝ)
    (h : ∀ β : MultiIndex m,
      HasDerivAt (fun t : ℝ => (f t).val β) (d.val β) a) :
    HasDerivAt f d a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_subtype_rng.mpr
  have hc : Tendsto
      (fun t : ℝ => fun β : MultiIndex m => (slope f a t).val β)
      (𝓝[≠] a) (𝓝 (fun β => d.val β)) := by
    apply tendsto_pi_nhds.mpr
    intro β
    have ht := (h β).tendsto_slope
    change Tendsto
      (fun t : ℝ => (t - a)⁻¹ • ((f t).val β - (f a).val β))
      (𝓝[≠] a) (𝓝 (d.val β)) at ht
    exact ht
  exact ((PiLp.continuous_toLp 2
    (fun _ : MultiIndex m => L²₃)).tendsto
      (fun β => d.val β)).comp hc

end StrongCoupling.Analysis.Sobolev

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- The coordinate-one multiindex in the order-two index set. -/
def secondOrderFirstIndex (j : Fin 3) : MultiIndex 2 :=
  (MultiIndex.zero 2).increment j (by
    simp [MultiIndex.degree, MultiIndex.zero])

@[simp] lemma secondOrderFirstIndex_degree (j : Fin 3) :
    (secondOrderFirstIndex j).degree = 1 := by
  unfold secondOrderFirstIndex
  rw [MultiIndex.degree_increment]
  simp [MultiIndex.degree, MultiIndex.zero]

/-- The H¹ graph of a first weak derivative of an H² vector. -/
def secondOrderDerivative (g : WeakSpace 2) (j : Fin 3) :
    WeakSpace 1 :=
  firstOrderOfWeakDerivatives
    (g.val (secondOrderFirstIndex j))
    (fun k => g.val ((secondOrderFirstIndex j).increment k (by simp)))
    (fun k φ => weakSpace_adjacent_identity g
      (secondOrderFirstIndex j) k (by simp) φ)

@[simp] lemma secondOrderDerivative_zero (g : WeakSpace 2) (j : Fin 3) :
    (secondOrderDerivative g j).val (MultiIndex.zero 1) =
      g.val (secondOrderFirstIndex j) :=
  firstOrderCoordinates_zero _ _

@[simp] lemma secondOrderDerivative_first (g : WeakSpace 2) (j k : Fin 3) :
    (secondOrderDerivative g j).val (firstIndex k) =
      g.val ((secondOrderFirstIndex j).increment k (by simp)) :=
  firstOrderCoordinates_first _ _ _

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped ContDiff Topology
namespace StrongCoupling.Analysis.Sobolev

variable {m : ℕ}

lemma continuous_sobolevMultiplication (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) :
    Continuous (multiply b hb C hC) := by
  have hcoord (β : MultiIndex m) :
      Continuous (fun g : WeakSpace m => productCoordinate β b hb C hC g.val) := by
    unfold productCoordinate
    refine continuous_finsetSum _ ?_
    intro γ _
    let M : L²₃ →L[ℂ] L²₃ :=
      boundedMultiplier (E := ℂ) (μ := (volume : Measure ℝ³))
        (coefficientDerivative γ b)
        (contDiff_coefficientDerivative γ hb).continuous.measurable (hC γ)
    simpa only [Function.comp_def, Pi.smul_def, coordinate_apply] using
      (M.continuous.comp (coordinate m (β.subIndex γ)).continuous).const_smul (β.chooseCoeff γ)
  have hA : Continuous (fun g : WeakSpace m => productAmbient b hb C hC g.val) := by
    simpa only [productAmbient, Function.comp_def] using
      (PiLp.continuous_toLp 2 (fun _ : MultiIndex m => L²₃)).comp
        (continuous_pi hcoord)
  exact hA.subtype_mk (fun g => productAmbient_mem b hb C hC g.property)

lemma sobolevMultiplication_tendsto (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ)
    (g : WeakSpace m) (f : ℕ → WeakSpace m)
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => multiply b hb C hC (f n)) atTop
      (𝓝 (multiply b hb C hC g)) :=
  ((continuous_sobolevMultiplication b hb C hC).tendsto g).comp hf

/-- On compact tests the graph multiplier is the compact
smooth product, by uniqueness of every graph's zeroth coordinate. -/
lemma sobolevMultiplication_compactTest (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (φ : Test) :
    multiply b hb C hC (ofTest m φ) =
      ofTest m (Test.mulSmooth b hb φ) := by
  apply weakSpace_zeroth_injective m
  change (multiply b hb C hC (ofTest m φ)).val (MultiIndex.zero m) =
    (ofTest m (Test.mulSmooth b hb φ)).val (MultiIndex.zero m)
  rw [multiply_zeroth]
  simp only [ofTest_zeroth]
  have hC0 : ∀ᵐ x ∂(volume : Measure ℝ³), ‖b x‖ ≤ C (MultiIndex.zero m) := by
    simpa only [coefficientDerivative_zero] using hC (MultiIndex.zero m)
  exact (Test.toLp_mulSmooth b hb hC0 φ).symm

end StrongCoupling.Analysis.Sobolev

end
