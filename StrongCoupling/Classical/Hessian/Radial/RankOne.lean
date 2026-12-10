module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Flux
public import StrongCoupling.Classical.Hessian.Radial.Integrability

/-!
# The rank-one correction in the radial linearization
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
open scoped Interval ContDiff
namespace StrongCoupling.Pekar

/-- The radial moment σ(h) with coefficient 4π. -/
def radialHomogeneousSigma (v : ℝ → ℝ) : ℝ :=
  4 * Real.pi * ∫ s in Set.Ioi (0 : ℝ), s * unitChoquardRadialProfile s * v s

/-- The ordinary normalized L₊ expression. No operator domain or
kernel property is included in this definition. -/
def unitLinearizedExpression (P : ℝ³ → ℝ)
    (x : ℝ³) : ℂ :=
  -spatialClassicalLaplacian (fun y => (P y : ℂ)) x + (P x : ℂ) -
    unitChoquardPotential x * (P x : ℂ) -
    2 * unitChoquardRepresentative x *
      coulombPotential (fun y => unitChoquardRepresentative y * (P y : ℂ)) x

/-- The homogeneous Volterra expression on h. -/
def unitHomogeneousExpression (P : ℝ³ → ℝ)
    (x : ℝ³) : ℂ :=
  -spatialClassicalLaplacian (fun y => (P y : ℂ)) x + (P x : ℂ) -
    unitChoquardPotential x * (P x : ℂ) +
    (radialHomogeneousVolterraTerm unitChoquardRadialProfile
      (radialHomogeneousProfile P) ‖x‖ : ℂ)

private lemma radial_cross_density_ae (P : ℝ³ → ℝ)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : WeakSpace 1)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ))) :
    crossDensity unitChoquard h =ᵐ[volume] (fun x =>
      unitChoquardRadialProfile ‖x‖ * radialHomogeneousProfile P ‖x‖) := by
  filter_upwards [unitChoquard_zeroth_ae, hh] with x hx hy
  change (star (unitChoquard.val (MultiIndex.zero 1) x) *
    h.val (MultiIndex.zero 1) x).re = _
  rw [hx, hy, unitChoquardRepresentative_radial_profile,
    radialHomogeneousProfile_radial P hrad]
  have hs : star (unitChoquardRadialProfile ‖x‖ : ℂ) =
      (unitChoquardRadialProfile ‖x‖ : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Signed radial H¹ data suffice to define σ and prove the rank-one identity for L₊. -/
theorem unitLinearized_rank_one (P : ℝ³ → ℝ)
    (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : WeakSpace 1)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ))) :
    IntegrableOn (fun s : ℝ => s * unitChoquardRadialProfile s *
      radialHomogeneousProfile P s) (Set.Ioi 0) volume ∧
    ∀ x, unitLinearizedExpression P x = unitHomogeneousExpression P x -
      (2 * radialHomogeneousSigma (radialHomogeneousProfile P) : ℝ) •
        unitChoquardRepresentative x := by
  let q := unitChoquardRadialProfile
  let v := radialHomogeneousProfile P
  let ρ : ℝ → ℝ := fun s => q s * v s
  have hc : Continuous ρ := unitChoquardRadialProfile_continuous.mul
    (radialHomogeneousProfile_contDiff P hP).continuous
  have hae := radial_cross_density_ae P hrad h hh
  have h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume :=
    (memLp_congr_ae hae).mp (crossDensity_memLp_one unitChoquard h)
  have h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume :=
    (memLp_congr_ae hae).mp (crossDensity_memLp_three unitChoquard h)
  have hi := signed_radial_newton_first_integrable ρ hc h₁ h₃
  have hf : (fun s : ℝ => s * ρ s) = (fun s => s * q s * v s) := by
    funext s
    dsimp only [ρ]
    ring
  refine ⟨?_, ?_⟩
  · rw [hf] at hi
    exact hi
  intro x
  have hden : (fun y => unitChoquardRepresentative y * (P y : ℂ)) =
      (fun y : ℝ³ => (ρ ‖y‖ : ℂ)) := by
    funext y
    rw [unitChoquardRepresentative_radial_profile, radialHomogeneousProfile_radial P hrad,
      ← Complex.ofReal_mul]
  have hd := signed_radial_newton_drop_spatial ρ hc h₁ h₃ x
  rw [coulombPotential_radial_zero ρ h₁ h₃] at hd
  rw [hf] at hd
  have hI : (∫ s in (0 : ℝ)..‖x‖, radialVolterraKernel ‖x‖ s * ρ s) =
      ∫ s in (0 : ℝ)..‖x‖, radialVolterraKernel ‖x‖ s * q s * v s := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [ρ]
    ring
  rw [hI] at hd
  unfold unitLinearizedExpression unitHomogeneousExpression
  rw [hden, unitChoquardRepresentative_radial_profile]
  change _ = _ - (2 * (4 * Real.pi * ∫ s in Set.Ioi (0 : ℝ), s * q s * v s) : ℝ) • (q ‖x‖ : ℂ)
  simp only [radialHomogeneousVolterraTerm, Complex.real_smul]
  push_cast at hd ⊢
  linear_combination (2 : ℂ) * (q ‖x‖ : ℂ) * hd

end StrongCoupling.Pekar

end
