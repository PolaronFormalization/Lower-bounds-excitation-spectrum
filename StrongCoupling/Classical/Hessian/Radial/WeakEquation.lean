module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Profile
public import StrongCoupling.Classical.Uniqueness.VolterraScaling

/-!
# The weak Choquard equation and cross testing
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

lemma unitChoquardPotential_continuous : Continuous unitChoquardPotential := by
  have hs : Continuous (fun x : ℝ³ => unitChoquardScale⁻¹ • x) :=
    by
      have hfun : ((fun _ : ℝ³ => unitChoquardScale⁻¹) •
          (id : ℝ³ → ℝ³)) =
          (fun x : ℝ³ => unitChoquardScale⁻¹ • x) := by
        funext x
        rfl
      rw [← hfun]
      exact continuous_const.smul continuous_id
  have hh : Continuous (fun x : ℝ³ =>
      ((-3 * massEnergy 1)⁻¹ : ℂ) *
        eulerPotential centeredMinimizer (unitChoquardScale⁻¹ • x)) :=
    continuous_const.mul (centeredPotential_continuous.comp hs)
  have he : unitChoquardPotential = fun x =>
      ((-3 * massEnergy 1)⁻¹ : ℂ) *
        eulerPotential centeredMinimizer (unitChoquardScale⁻¹ • x) :=
    funext unitChoquardPotential_eq
  rw [he]
  exact hh

lemma exists_unitChoquardPotential_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ³,
      ‖unitChoquardPotential x‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := centeredPotential_bounded
  refine ⟨‖((-3 * massEnergy 1)⁻¹ : ℂ)‖ * C,
    mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro x
  rw [unitChoquardPotential_eq, norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

/-- The normalized equation has both sides in L². -/
theorem exists_unitChoquard_weak_solution :
    ∃ f : L²₃,
      f =ᵐ[volume] (fun x => unitChoquardPotential x * unitChoquardRepresentative x) ∧
      WeakLaplacianEquation 1 (unitChoquard.val (MultiIndex.zero 1)) f := by
  obtain ⟨B, hB, hb⟩ := exists_unitChoquardPotential_bound
  have hm := unitChoquardPotential_continuous.measurable
  have hba : ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖unitChoquardPotential x‖ ≤ B := Eventually.of_forall hb
  let f : L²₃ := boundedMultiplier unitChoquardPotential hm hba
    (unitChoquard.val (MultiIndex.zero 1))
  have hf : f =ᵐ[volume] (fun x => unitChoquardPotential x *
      unitChoquardRepresentative x) := by
    filter_upwards [(boundedMultiplier_ae unitChoquardPotential hm hba
      (unitChoquard.val (MultiIndex.zero 1))).symm,
      unitChoquard_zeroth_ae] with x hx hy
    change f x = unitChoquardPotential x *
      unitChoquard.val (MultiIndex.zero 1) x at hx
    rw [hx, hy]
  refine ⟨f, hf, ?_⟩
  apply weakLaplacianEquation_of_classical 1 _ f unitChoquardRepresentative
    (fun x => unitChoquardPotential x * unitChoquardRepresentative x)
    unitChoquardRepresentative_contDiff unitChoquard_zeroth_ae hf
  intro x
  simpa only [Complex.ofReal_one, one_mul] using unitChoquard_classical_equation x

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma unitChoquardPotential_im (x : ℝ³) :
    (unitChoquardPotential x).im = 0 := by
  unfold unitChoquardPotential
  have hρ : (fun y : ℝ³ => (‖unitChoquardRepresentative y‖ ^ 2 : ℂ)) =
      (fun y => ((‖unitChoquardRepresentative y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    norm_cast
  rw [hρ]
  exact coulombPotential_ofReal_im (fun y => ‖unitChoquardRepresentative y‖ ^ 2) x

/-- Testing the homogeneous equation against Q gives ⟨Q,Wv⟩ = 0. -/
theorem unitChoquard_homogeneous_cross_test
    (v f w : L²₃)
    (hf : f =ᵐ[volume] (fun x => unitChoquardPotential x * v x - w x))
    (hv : WeakLaplacianEquation 1 v f) :
    ⟪unitChoquard.val (MultiIndex.zero 1), w⟫_ℂ = 0 := by
  obtain ⟨g, hg, hQ⟩ := exists_unitChoquard_weak_solution
  let Q : L²₃ := unitChoquard.val (MultiIndex.zero 1)
  have hc := weakLaplacianEquation_cross_inner 1 Q v g f hQ hv
  have he : ⟪Q, w⟫_ℂ = ⟪g, v⟫_ℂ - ⟪Q, f⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_sub (L2.integrable_inner (𝕜 := ℂ) g v)
        (L2.integrable_inner (𝕜 := ℂ) Q f)]
    apply integral_congr_ae
    filter_upwards [hg, hf, unitChoquard_zeroth_ae] with x hx hy hqx
    have hstar : star (unitChoquardPotential x) = unitChoquardPotential x := by
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re]
      · simp only [Complex.star_def, Complex.conj_im, unitChoquardPotential_im, neg_zero]
    change ⟪Q x, w x⟫_ℂ = ⟪g x, v x⟫_ℂ - ⟪Q x, f x⟫_ℂ
    change Q x = unitChoquardRepresentative x at hqx
    rw [hx, hy, hqx]
    simp only [RCLike.inner_apply', starRingEnd_apply, star_mul, hstar]
    ring
  rw [he, hc, sub_self]

end StrongCoupling.Pekar

end
