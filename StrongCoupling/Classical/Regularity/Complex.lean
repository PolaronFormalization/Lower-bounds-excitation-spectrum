module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.ProductRule
public import StrongCoupling.Analysis.Sobolev.Representatives
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.MinimizerModulus
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Reflection.YukawaRepresentation
public import StrongCoupling.Classical.Regularity.Bootstrap
public import StrongCoupling.Classical.Regularity.Potential
public import StrongCoupling.Analysis.Sobolev.Products

/-!
# Smoothness of complex minimizers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma coulombPotential_eq_of_density_ae {u v : WeakSpace 1}
    (he : electronDensity u =ᵐ[volume] electronDensity v) :
    eulerPotential u = eulerPotential v := by
  funext x
  unfold eulerPotential
  apply congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z)
  unfold coulombPotential
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

/-- The real nonnegative modulus minimizer has exactly the same original
Coulomb potential at every point as the complex minimizer. -/
theorem exists_modulus_minimizer_same_potential (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ v : RealWeakSpace 1,
      v.val (MultiIndex.zero 1) =ᵐ[volume]
        (fun x => (‖u.val (MultiIndex.zero 1) x‖ : ℂ)) ∧
      (∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re) ∧
      ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1 ∧
      eulerPotential u = eulerPotential (RealWeakSpace.toComplex v) := by
  obtain ⟨v, hv, hpos, hm, he, _⟩ := exists_modulus_minimizer u hmass henergy
  refine ⟨v, hv, hpos, hm, he.trans henergy, ?_⟩
  apply coulombPotential_eq_of_density_ae
  filter_upwards [hv] with x hx
  change ‖u.val (MultiIndex.zero 1) x‖ ^ 2 =
    ‖v.val (MultiIndex.zero 1) x‖ ^ 2
  rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

/-- The potential of every normalized complex minimizer is smooth;
no reality or phase regularity of that electron is assumed. -/
theorem minimizer_potential_contDiff_infty (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ContDiff ℝ ∞ (eulerPotential u) := by
  obtain ⟨v, _, _, hm, he, hpot⟩ :=
    exists_modulus_minimizer_same_potential u hmass henergy
  rw [hpot]
  exact coulombPotential_contDiff_infty_of_allSobolev
    (RealWeakSpace.toComplex v) (RealWeakSpace.coordinate_ae_real v (MultiIndex.zero 1))
    (exists_minimizer_all_sobolev (RealWeakSpace.toComplex v) hm he
      (RealWeakSpace.coordinate_ae_real v (MultiIndex.zero 1)))

/-- Every finite admitted family of derivatives of the potential
is bounded pointwise, also for complex minimizers. -/
theorem exists_complex_minimizer_potential_derivative_bounds
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : MultiIndex m → ℝ, (∀ γ, 0 ≤ C γ) ∧
      ∀ (γ : MultiIndex m) (x : ℝ³),
        ‖coefficientDerivative γ (eulerPotential u) x‖ ≤ C γ := by
  obtain ⟨v, _, _, hvMass, hvEnergy, hpot⟩ :=
    exists_modulus_minimizer_same_potential u hmass henergy
  have hvReal := RealWeakSpace.coordinate_ae_real v (MultiIndex.zero 1)
  obtain ⟨w, hw⟩ := exists_minimizer_all_sobolev
    (RealWeakSpace.toComplex v) hvMass hvEnergy hvReal m
  rw [hpot]
  exact exists_highOrderPotential_derivative_bounds hm
    (RealWeakSpace.toComplex v) w hw hvReal

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

theorem complex_minimizer_bootstrap_step {m : ℕ} (hm : 2 ≤ m)
    (u : WeakSpace 1) (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1))
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ w : WeakSpace (m + 2),
      w.val (MultiIndex.zero (m + 2)) = u.val (MultiIndex.zero 1) := by
  obtain ⟨C, _, hCpoint⟩ :=
    exists_complex_minimizer_potential_derivative_bounds u hmass henergy m hm
  have hb : ContDiff ℝ m (eulerPotential u) :=
    (minimizer_potential_contDiff_infty u hmass henergy).of_le (by simp)
  have hC : ∀ γ, ∀ᵐ x ∂volume,
      ‖coefficientDerivative γ (eulerPotential u) x‖ ≤ C γ :=
    fun γ => Eventually.of_forall (hCpoint γ)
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

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace StrongCoupling.Pekar

/-- Every finite graph order represents the same original complex electron. -/
theorem exists_complex_minimizer_all_sobolev (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (m : ℕ) :
    ∃ v : WeakSpace m,
      v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1) := by
  have heven : ∀ n : ℕ, ∃ v : WeakSpace (2 * n + 2),
      v.val (MultiIndex.zero (2 * n + 2)) = u.val (MultiIndex.zero 1) := by
    intro n
    induction n with
    | zero =>
      simpa only [Nat.mul_zero, Nat.zero_add] using
        exists_minimizer_sobolev_two u hmass henergy
    | succ n ih =>
      obtain ⟨v, hv⟩ := ih
      have hstep := complex_minimizer_bootstrap_step (m := 2 * n + 2)
        (by omega) u v hv hmass henergy
      have hidx : 2 * n + 2 + 2 = 2 * (n + 1) + 2 := by omega
      change ∃ v : WeakSpace (2 * (n + 1) + 2),
        v.val (MultiIndex.zero (2 * (n + 1) + 2)) = u.val (MultiIndex.zero 1)
      rw [← hidx]
      exact hstep
  obtain ⟨v, hv⟩ := heven m
  obtain ⟨w, hw⟩ := exists_weakSpace_of_order_le
    (n := m) (m := 2 * m + 2) (by omega) v
  exact ⟨w, hw.trans hv⟩

/-- Full classical smoothness of the complex minimizer representative,
with all coordinate-word derivatives continuous, bounded and vanishing at
infinity, together with smoothness of its original Coulomb Euler potential. -/
theorem complex_minimizer_smooth (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ContDiff ℝ ∞ (minimizerRepresentative u) ∧
      (∀ w : List (Fin 3),
        Continuous (coordinateWordDerivative w (minimizerRepresentative u)) ∧
        Tendsto (coordinateWordDerivative w (minimizerRepresentative u))
          (cocompact ℝ³) (𝓝 0) ∧
        Bornology.IsBounded (range
          (coordinateWordDerivative w (minimizerRepresentative u)))) ∧
      ContDiff ℝ ∞ (eulerPotential u) := by
  have hall := exists_complex_minimizer_all_sobolev u hmass henergy
  have hrep := continuous_representative_smooth_of_all_sobolev_orders
    (u.val (MultiIndex.zero 1)) hall
    (continuous_minimizerRepresentative u)
    (minimizerRepresentative_ae u hmass henergy).symm
  exact ⟨hrep.1, hrep.2, minimizer_potential_contDiff_infty u hmass henergy⟩

/-- The same potential has bounded derivatives through every finite admitted
order; this is a statement about the potential, not a replacement. -/
theorem complex_minimizer_potential_all_derivative_bounds
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∀ m : ℕ, 2 ≤ m → ∃ C : MultiIndex m → ℝ, (∀ γ, 0 ≤ C γ) ∧
      ∀ (γ : MultiIndex m) (x : ℝ³),
        ‖coefficientDerivative γ (eulerPotential u) x‖ ≤ C γ :=
  fun m hm => exists_complex_minimizer_potential_derivative_bounds u hmass henergy m hm

end StrongCoupling.Pekar

end
