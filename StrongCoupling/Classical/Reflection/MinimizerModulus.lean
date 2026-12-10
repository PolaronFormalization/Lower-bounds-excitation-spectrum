module

public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Infimum

/-!
# Modulus of a Pekar minimizer

The density determines the optimal field. The modulus leaves this density
unchanged, so minimality turns the gradient inequality into equality.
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

lemma optimalField_eq_of_density_ae {u v : WeakSpace 1}
    (he : electronDensity u =ᵐ[volume] electronDensity v) :
    optimalField u = optimalField v := by
  apply Lp.ext
  filter_upwards [optimalField_ae u, optimalField_ae v] with x hx hy
  rw [hx, hy]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with y h
  rw [h]

private lemma integral_gradient_sq (u : WeakSpace 1) :
    (∫ x, ∑ j : Fin 3, ‖u.val (firstIndex j) x‖ ^ 2) = gradientNorm u ^ 2 := by
  have hi (j : Fin 3) : Integrable (fun x => ‖u.val (firstIndex j) x‖ ^ 2) volume :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  simp only [← MathPhys.L2.norm_sq (𝕜 := ℂ)]
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

/-- Every normalized minimizer has a nonnegative real modulus minimizer. Equality of
kinetic energies is a consequence of minimality. -/
theorem exists_modulus_minimizer (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ v : RealWeakSpace 1,
      v.val (MultiIndex.zero 1) =ᵐ[volume]
        (fun x => (‖u.val (MultiIndex.zero 1) x‖ : ℂ)) ∧
      (∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re) ∧
      ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy (RealWeakSpace.toComplex v) = electronEnergy u ∧
      gradientNorm (RealWeakSpace.toComplex v) ^ 2 = gradientNorm u ^ 2 := by
  obtain ⟨v, hv, _, hgrad⟩ := exists_modulus u
  let w := RealWeakSpace.toComplex v
  have hden : electronDensity w =ᵐ[volume] electronDensity u := by
    filter_upwards [hv] with x hx
    change ‖v.val (MultiIndex.zero 1) x‖ ^ 2 =
      ‖u.val (MultiIndex.zero 1) x‖ ^ 2
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hfield : optimalField w = optimalField u := optimalField_eq_of_density_ae hden
  have hm : ‖w.val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    calc
      _ = ‖u.val (MultiIndex.zero 1)‖ ^ 2 := by
        rw [MathPhys.L2.norm_sq (𝕜 := ℂ), MathPhys.L2.norm_sq (𝕜 := ℂ)]
        exact integral_congr_ae hden
      _ = 1 := hmass
  have hi (g : WeakSpace 1) : Integrable
      (fun x => ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ (fun j _ =>
      (Lp.memLp (g.val (firstIndex j))).integrable_norm_pow (by norm_num))
  have hkin : gradientNorm w ^ 2 ≤ gradientNorm u ^ 2 := by
    have h := integral_mono_ae (hi w) (hi u) hgrad
    rwa [integral_gradient_sq, integral_gradient_sq] at h
  have hupper : electronEnergy w ≤ electronEnergy u := by
    unfold electronEnergy
    rw [hfield]
    exact sub_le_sub_right hkin _
  have he : electronEnergy w = electronEnergy u :=
    le_antisymm hupper (henergy.trans_le (massEnergy_le hm))
  have hkinEq : gradientNorm w ^ 2 = gradientNorm u ^ 2 := by
    unfold electronEnergy at he
    rw [hfield] at he
    linarith
  refine ⟨v, hv, ?_, hm, he, hkinEq⟩
  filter_upwards [hv] with x hx
  rw [hx, Complex.ofReal_re]
  exact norm_nonneg _

end StrongCoupling.Pekar

end
