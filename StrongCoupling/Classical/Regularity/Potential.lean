module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Algebra
public import StrongCoupling.Analysis.Sobolev.CoulombRegularity
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.ProductRule
public import StrongCoupling.Analysis.Sobolev.SquarePotential
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Analysis.Sobolev.Products

/-!
# High-order bounds for the self-consistent potential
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
namespace StrongCoupling.Pekar

/-- The high-order square is the squared-modulus density for an
actually real electron class. -/
theorem product_square_eq_coulombDensity {m : ℕ} (hm : 2 ≤ m)
    (u : WeakSpace 1) (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0) :
    (product hm v v).val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => (electronDensity u x : ℂ)) := by
  filter_upwards [product_zeroth_ae hm v v, hu] with x hp hx
  rw [hp, hv]
  let z := u.val (MultiIndex.zero 1) x
  have hz : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hx
  change z * z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [hz]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow, pow_two]

/-- The integral defining the Coulomb potential depends only on the density
class, so the preceding identification holds at every spatial point. -/
theorem coulombPotential_product_square {m : ℕ} (hm : 2 ≤ m)
    (u : WeakSpace 1) (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (x : ℝ³) :
    coulombPotential ((product hm v v).val (MultiIndex.zero m)) x =
      coulombPotential (fun y => (electronDensity u y : ℂ)) x := by
  unfold coulombPotential
  apply integral_congr_ae
  filter_upwards [product_square_eq_coulombDensity hm u v hv hu] with y hy
  exact congrArg (fun z : ℂ => (‖x - y‖⁻¹ : ℂ) * z) hy

/-- Exact normalization of the high-order density potential used in the
Pekar bootstrap; no new potential or density carrier is introduced. -/
theorem coulombPotential_eq_highOrder_square {m : ℕ} (hm : 2 ≤ m)
    (u : WeakSpace 1) (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (x : ℝ³) :
    eulerPotential u x = (1 / (2 * Real.pi) : ℂ) *
      coulombPotential ((product hm v v).val (MultiIndex.zero m)) x := by
  rw [coulombPotential_product_square hm u v hv hu]
  rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

private lemma coordinateWordDerivative_complex_const_mul (w : List (Fin 3))
    (c : ℂ) (f : ℝ³ → ℂ) :
    coordinateWordDerivative w (fun x => c * f x) =
      (fun x => c * coordinateWordDerivative w f x) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ
      (coordinateWordDerivative w (fun y => c * f y)) x (axis j)) = _
    rw [ih]
    funext x
    change fderiv ℝ (c • coordinateWordDerivative w f) x (axis j) = _
    rw [fderiv_const_smul_field]
    rfl

/-- Actual pointwise bounds for every admitted coefficient derivative. These
supply the AE bounds of the finite-order Sobolev multiplier directly. -/
theorem exists_highOrderPotential_derivative_bounds {m : ℕ} (hm : 2 ≤ m)
    (u : WeakSpace 1) (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0) :
    ∃ C : MultiIndex m → ℝ, (∀ γ, 0 ≤ C γ) ∧
      ∀ (γ : MultiIndex m) (x : ℝ³),
        ‖coefficientDerivative γ (eulerPotential u) x‖ ≤ C γ := by
  let ρ := product hm v v
  have hρ : ρ.val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => (electronDensity u x : ℂ)) :=
    product_square_eq_coulombDensity hm u v hv hu
  have h1 : Integrable (ρ.val (MultiIndex.zero m)) volume := by
    have hd : MemLp (fun x => (electronDensity u x : ℂ)) 1 volume :=
      (memLp_electronDensity_one u).ofReal
    exact (memLp_one_iff_integrable.mp hd).congr hρ.symm
  have h3 : MemLp (ρ.val (MultiIndex.zero m)) 3 volume :=
    (memLp_congr_ae hρ.symm).mp ((memLp_electronDensity_three u).ofReal)
  obtain ⟨B, hB, hb⟩ := exists_coulombPotential_derivative_bound m
  let c : ℂ := 1 / (2 * Real.pi)
  let N := (∫ x, ‖ρ.val (MultiIndex.zero m) x‖) + ‖ρ‖
  have hN : 0 ≤ N := add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _)
  refine ⟨fun _ => ‖c‖ * (B * N), fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg hB hN), ?_⟩
  intro γ x
  have he : eulerPotential u =
      (fun y => c * coulombPotential (ρ.val (MultiIndex.zero m)) y) := by
    funext y
    exact coulombPotential_eq_highOrder_square hm u v hv hu y
  unfold coefficientDerivative
  rw [he, coordinateWordDerivative_complex_const_mul]
  change ‖c * coordinateWordDerivative γ.word
    (coulombPotential (ρ.val (MultiIndex.zero m))) x‖ ≤ ‖c‖ * (B * N)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb ρ h1 h3 γ x) (norm_nonneg c)

/-- The exact multiplier-facing AE version of the pointwise certificate. -/
theorem exists_highOrderPotential_ae_derivative_bounds {m : ℕ} (hm : 2 ≤ m)
    (u : WeakSpace 1) (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0) :
    ∃ C : MultiIndex m → ℝ, (∀ γ, 0 ≤ C γ) ∧
      ∀ γ, ∀ᵐ x ∂volume,
        ‖coefficientDerivative γ (eulerPotential u) x‖ ≤ C γ := by
  obtain ⟨C, hC, hc⟩ := exists_highOrderPotential_derivative_bounds hm u v hv hu
  exact ⟨C, hC, fun γ => Eventually.of_forall (hc γ)⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

theorem coulombPotential_contDiff_of_highOrder {m : ℕ} (hm : 2 ≤ m)
    (u : WeakSpace 1) (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1))
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0) :
    ContDiff ℝ m (eulerPotential u) := by
  have he : eulerPotential u = fun x => (1 / (2 * Real.pi) : ℂ) *
      coulombPotential ((product hm v v).val (MultiIndex.zero m)) x := by
    funext x
    exact coulombPotential_eq_highOrder_square hm u v hv hu x
  rw [he]
  exact contDiff_const.mul (square_coulombPotential_contDiff hm v)

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

theorem coulombPotential_contDiff_infty_of_allSobolev
    (u : WeakSpace 1)
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (hall : ∀ m : ℕ, ∃ v : WeakSpace m,
      v.val (MultiIndex.zero m) = u.val (MultiIndex.zero 1)) :
    ContDiff ℝ ∞ (eulerPotential u) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro m _
  obtain ⟨v, hv⟩ := hall (m + 2)
  have hm : 2 ≤ m + 2 := by omega
  exact (coulombPotential_contDiff_of_highOrder hm u v hv hu).of_le
    (by exact_mod_cast (Nat.le_add_right m 2))

end StrongCoupling.Pekar

end
