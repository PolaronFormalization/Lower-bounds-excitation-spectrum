module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.ProductRule
public import StrongCoupling.Analysis.Sobolev.Representatives
public import StrongCoupling.Analysis.Sobolev.Resolvent
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.YukawaResolvent
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.Virial
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Reflection.YukawaRepresentation
public import StrongCoupling.Classical.Regularity.Potential
public import StrongCoupling.Analysis.Sobolev.Products

/-!
# Elliptic regularity of nonnegative minimizers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem minimizer_bootstrap_gain (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    {m : ℕ} (f : WeakSpace m)
    (hf : f.val (MultiIndex.zero m) = potentialTimesElectron u) :
    ∃ g : WeakSpace (m + 2),
      g.val (MultiIndex.zero (m + 2)) = u.val (MultiIndex.zero 1) := by
  have hu := minimizer_eq_yukawaInverse u hmass henergy
  have heq := yukawaInverse_fourier_equation (-3 * massEnergy 1)
    neg_three_mul_massEnergy_pos (potentialTimesElectron u)
  rw [← hu, ← hf] at heq
  obtain ⟨g, hg, _⟩ := exists_weakSpace_of_fourier_resolvent
    (-3 * massEnergy 1) neg_three_mul_massEnergy_pos
    (u.val (MultiIndex.zero 1)) f heq
  exact ⟨g, hg⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem minimizer_bootstrap_step {m : ℕ} (hm : 2 ≤ m)
    (u : WeakSpace 1) (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ w : WeakSpace (m + 2),
      w.val (MultiIndex.zero (m + 2)) = u.val (MultiIndex.zero 1) := by
  obtain ⟨C, _, hC⟩ := exists_highOrderPotential_ae_derivative_bounds hm u v hv hu
  let hb := coulombPotential_contDiff_of_highOrder hm u v hv hu
  let f := finiteSobolevMultiplication (eulerPotential u) hb C hC v
  have hf : f.val (MultiIndex.zero m) = potentialTimesElectron u := by
    apply Lp.ext
    have he := finiteSobolevMultiplication_zeroth_ae
      (eulerPotential u) hb C hC v
    have hp := potentialMul_ae u (u.val (MultiIndex.zero 1))
    filter_upwards [he, hp] with x heq hpq
    change f.val (MultiIndex.zero m) x = potentialTimesElectron u x
    rw [heq]
    change eulerPotential u x * v.val (MultiIndex.zero m) x =
      potentialMul u (u.val (MultiIndex.zero 1)) x
    rw [hpq]
    exact congrArg (fun z : ℂ => eulerPotential u x * z)
      (congrArg (fun z : L²₃ => z x) hv)
  exact minimizer_bootstrap_gain u hmass henergy f hf

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

/-- Iterating the elliptic bootstrap preserves the zeroth
L² class at each even order. No smoothness hypothesis is assumed. -/
theorem exists_minimizer_sobolev_even (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0) :
    ∀ n : ℕ, ∃ v : WeakSpace (2 * n + 2),
      v.val (MultiIndex.zero (2 * n + 2)) = u.val (MultiIndex.zero 1) := by
  intro n
  induction n with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_add] using
      exists_minimizer_sobolev_two u hmass henergy
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    have hstep := minimizer_bootstrap_step (m := 2 * n + 2)
      (by omega) u v hv hu hmass henergy
    have hidx : 2 * n + 2 + 2 = 2 * (n + 1) + 2 := by omega
    change ∃ v : WeakSpace (2 * (n + 1) + 2),
      v.val (MultiIndex.zero (2 * (n + 1) + 2)) = u.val (MultiIndex.zero 1)
    rw [← hidx]
    exact hstep

/-- Every finite order is represented in the weak graph by the
same electron class as the given normalized real minimizer. -/
theorem exists_minimizer_all_sobolev (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (m : ℕ) :
    ∃ v : WeakSpace m,
      v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1) := by
  obtain ⟨v, hv⟩ := exists_minimizer_sobolev_even u hmass henergy hu m
  obtain ⟨w, hw⟩ := exists_weakSpace_of_order_le
    (n := m) (m := 2 * m + 2) (by omega) v
  exact ⟨w, hw.trans hv⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace StrongCoupling.Pekar

theorem real_minimizer_smooth (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0) :
    ContDiff ℝ ∞ (minimizerRepresentative u) ∧
      (∀ w : List (Fin 3),
        Continuous (coordinateWordDerivative w (minimizerRepresentative u)) ∧
        Tendsto (coordinateWordDerivative w (minimizerRepresentative u))
          (cocompact ℝ³) (𝓝 0) ∧
        Bornology.IsBounded (range
          (coordinateWordDerivative w (minimizerRepresentative u)))) ∧
      ContDiff ℝ ∞ (eulerPotential u) := by
  have hall := exists_minimizer_all_sobolev u hmass henergy hu
  have hrep := continuous_representative_smooth_of_all_sobolev_orders
    (u.val (MultiIndex.zero 1)) hall
    (continuous_minimizerRepresentative u)
    (minimizerRepresentative_ae u hmass henergy).symm
  exact ⟨hrep.1, hrep.2, coulombPotential_contDiff_infty_of_allSobolev u hu hall⟩

end StrongCoupling.Pekar

end
