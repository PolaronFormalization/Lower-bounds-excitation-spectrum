module

public import StrongCoupling.Analysis.Sobolev.WeightedNorm

/-!
# The H¹ norm in Fourier space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Finset
namespace StrongCoupling.Analysis.Sobolev

lemma coordinateMonomial_firstIndex (j : Fin 3) (k : ℝ³) :
    coordinateMonomial (firstIndex j) k = k j := by
  classical
  simp [coordinateMonomial, firstIndex_apply]

lemma firstOrder_weighted_integrand (u : L²₃) (k : ℝ³) :
    ‖weightedFourier 1 u k‖ ^ 2 =
      ∑ β : MultiIndex 1,
        ‖(coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k‖ ^ 2 := by
  have hz : coordinateMonomial (MultiIndex.zero 1) k = 1 := by
    simp [coordinateMonomial, MultiIndex.zero]
  rw [weightedFourier_norm_sq, sum_firstOrderIndex]
  simp only [pow_one, hz, Complex.ofReal_one, one_mul,
    coordinateMonomial_firstIndex, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  ring

/-- For m=1 the physical polynomial weight gives exactly the graph norm. -/
theorem firstOrder_weightedFourierClass_norm_sq (g : WeakSpace 1) :
    ‖weightedFourierClass g‖ ^ 2 = ‖g‖ ^ 2 := by
  rw [weightedFourierClass_norm_sq, ← integral_coordinateMomentSum g]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (firstOrder_weighted_integrand _)

/-- The weighted Fourier norm squared is the sum of the mass and kinetic energy. -/
theorem firstOrder_weightedFourierClass_norm_sq_gradient (g : WeakSpace 1) :
    ‖weightedFourierClass g‖ ^ 2 =
      ‖g.val (MultiIndex.zero 1)‖ ^ 2 + gradientNorm g ^ 2 := by
  rw [firstOrder_weightedFourierClass_norm_sq, firstOrder_norm_sq]

end StrongCoupling.Analysis.Sobolev

end
