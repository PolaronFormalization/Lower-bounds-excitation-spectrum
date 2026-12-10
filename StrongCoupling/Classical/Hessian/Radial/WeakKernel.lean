module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Orthogonal
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Bootstrap
public import StrongCoupling.Classical.Hessian.Radial.Elimination

/-!
# Triviality of the weak radial kernel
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
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma smooth_real_representative_radial_of_pullback
    (h : L²₃) (P : ℝ³ → ℝ)
    (hP : Continuous P) (hh : h =ᵐ[volume] (fun x => (P x : ℂ)))
    (hrad : ∀ U : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      orthogonalPullback U h = h) :
    ∀ x y, ‖x‖ = ‖y‖ → P x = P y := by
  have hinv (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
      ∀ x, P (U x) = P x := by
    have htrans := (U.measurePreserving).quasiMeasurePreserving.ae hh
    have hae : (fun x => (P (U x) : ℂ)) =ᵐ[volume] (fun x => (P x : ℂ)) := by
      have hp := orthogonalPullback_ae U h
      rw [hrad U] at hp
      filter_upwards [htrans, hp, hh] with x hx hy hz
      exact hx.symm.trans (hy.symm.trans hz)
    have he := continuous_eq_of_ae_eq_volume
      (Complex.continuous_ofReal.comp (hP.comp U.continuous))
      (Complex.continuous_ofReal.comp hP) hae
    intro x
    apply Complex.ofReal_injective
    simpa only [Function.comp_apply] using congrFun he x
  intro x y hxy
  let U : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    (ℝ ∙ (x - y))ᗮ.reflection
  have hU : U x = y := Submodule.reflection_sub hxy
  simpa only [hU] using (hinv U x).symm

/-- Every real radial weak null vector has a smooth radial representative. -/
theorem exists_unitLinearized_smooth_radial
    (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (unitLinearizedSource h))
    (hrad : ∀ U : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      orthogonalPullback U (h.val (MultiIndex.zero 1)) = h.val (MultiIndex.zero 1)) :
    ∃ P : ℝ³ → ℝ, ContDiff ℝ ∞ P ∧
      (∀ x y, ‖x‖ = ‖y‖ → P x = P y) ∧
      h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)) := by
  obtain ⟨P, hP, hh⟩ := exists_unitLinearized_smooth_real h hr hw
  exact ⟨P, hP, smooth_real_representative_radial_of_pullback _ P hP.continuous hh hrad, hh⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma unitLinearized_classical_of_weak
    (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (P : ℝ³ → ℝ) (hP : ContDiff ℝ ∞ P)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (unitLinearizedSource h)) :
    ∀ x, unitLinearizedExpression P x = 0 := by
  let F : ℝ³ → ℂ := fun x =>
    unitChoquardPotential x * (P x : ℂ) +
      (2 : ℂ) * (unitLinearizedCoulomb h x * unitChoquardRepresentative x)
  have hC : Continuous (unitLinearizedCoulomb h) :=
    (coulombPotential_continuous_vanishes
      (crossDensity_memLp_one unitChoquard h).ofReal
      (crossDensity_memLp_three unitChoquard h).ofReal).1
  have hPC : ContDiff ℝ ∞ (fun x => (P x : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hF : Continuous F :=
    (unitChoquardPotential_continuous.mul hPC.continuous).add
      (continuous_const.mul (hC.mul unitChoquardRepresentative_contDiff.continuous))
  have hf : unitLinearizedSource h =ᵐ[volume] F := by
    filter_upwards [unitLinearizedSource_ae h, hh] with x hx hy
    dsimp only [F]
    rw [hx, hy]
  have he := classicalLaplacian_eq_of_weak 1 _ _ (fun x => (P x : ℂ)) F hPC hF hh hf hw
  have hpot (x : ℝ³) : unitLinearizedCoulomb h x =
      coulombPotential (fun y => unitChoquardRepresentative y * (P y : ℂ)) x := by
    rw [unitLinearizedCoulomb_eq_real h hr]
    unfold coulombPotential
    apply integral_congr_ae
    filter_upwards [hh] with y hy
    rw [hy]
  intro x
  have hx := he x
  dsimp only [F] at hx
  rw [hpot x] at hx
  simp only [Complex.ofReal_one, one_mul] at hx
  unfold unitLinearizedExpression
  linear_combination hx

theorem unitLinearized_weak_radial_kernel_trivial
    (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (hrad : ∀ U : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      orthogonalPullback U (h.val (MultiIndex.zero 1)) = h.val (MultiIndex.zero 1))
    (hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (unitLinearizedSource h)) :
    h = 0 := by
  obtain ⟨P, hP, hPrad, hh⟩ := exists_unitLinearized_smooth_radial h hr hw hrad
  exact (unitLinearized_smooth_radial_kernel_trivial P hP hPrad h hh
    (unitLinearized_classical_of_weak h hr P hP hh hw)).2

end StrongCoupling.Pekar

end
