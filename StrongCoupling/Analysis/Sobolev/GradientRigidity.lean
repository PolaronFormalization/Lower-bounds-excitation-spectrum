module

public import StrongCoupling.Analysis.Compactness.Poincare
public import StrongCoupling.Analysis.Sobolev

/-!
# Vanishing gradient on a cube
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Compactness

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
namespace StrongCoupling.Analysis.Sobolev

/-- Vanishing restricted weak derivatives force the zeroth
representative to equal its ordinary cube mean almost everywhere. -/
theorem sobolev_cube_constant_of_zero_gradient (g : WeakSpace 1)
    (a b : ℝ) (hab : a < b)
    (hd : ∀ j : Fin 3, LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (coordinateCube a b) (g.val (firstIndex j)) = 0) :
    ∃ c : ℂ, g.val (MultiIndex.zero 1) =ᵐ[volume.restrict (coordinateCube a b)]
      (fun _ => c) := by
  let μ : Measure ℝ³ := volume.restrict (coordinateCube a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_coordinateCube a b hab.le
  let c : ℂ := ((volume : Measure ℝ³).real (coordinateCube a b))⁻¹ •
    (∫ y in coordinateCube a b, g.val (MultiIndex.zero 1) y)
  have hzero (j : Fin 3) : g.val (firstIndex j) =ᵐ[μ] (fun _ => (0 : ℂ)) := by
    have he := LpToLpRestrictCLM_coeFn ℂ (coordinateCube a b) (g.val (firstIndex j))
    rw [hd j] at he
    exact he.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  have hsum : (fun x => ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2) =ᵐ[μ]
      (fun _ => (0 : ℝ)) := by
    have hh : ∀ᵐ x ∂μ, ∀ j : Fin 3, g.val (firstIndex j) x = 0 :=
      (ae_all_iff).mpr hzero
    filter_upwards [hh] with x hx
    simp only [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  have hp := poincare_cube g a b hab
  have hright : (∫ x in coordinateCube a b,
      ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2) = 0 := by
    exact integral_eq_zero_of_ae hsum
  rw [hright, mul_zero] at hp
  have hm : MemLp (g.val (MultiIndex.zero 1)) 2 μ :=
    (Lp.memLp _).mono_measure Measure.restrict_le_self
  have hm' : MemLp (fun x => g.val (MultiIndex.zero 1) x - c) 2 μ :=
    hm.sub (memLp_const c)
  have hi : Integrable (fun x => ‖g.val (MultiIndex.zero 1) x - c‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mp hm'
  have hle : (∫ x, ‖g.val (MultiIndex.zero 1) x - c‖ ^ 2 ∂μ) ≤ 0 := hp
  have heq : (∫ x, ‖g.val (MultiIndex.zero 1) x - c‖ ^ 2 ∂μ) = 0 :=
    le_antisymm hle (integral_nonneg (fun x => sq_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi).mp heq
  refine ⟨c, ?_⟩
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

end StrongCoupling.Analysis.Sobolev

end
