module

public import StrongCoupling.Analysis.Spectral.Complexification
public import StrongCoupling.Analysis.Spectral.OrthonormalSeries
public import StrongCoupling.Classical.Hessian.Operator.Summability

/-!
# Real fields and their complex inclusion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Spectral

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

/-- Canonical real-linear inclusion for the Hessian acting on real fields. -/
abbrev hessianRealFieldInclusion :
    Lp ℝ 2 (volume : Measure ℝ³) →L[ℝ] L²₃ :=
  StrongCoupling.Analysis.Spectral.realInclusion

lemma hessianRealFieldInclusion_ae (f : Lp ℝ 2 (volume : Measure ℝ³)) :
    hessianRealFieldInclusion f =ᵐ[volume] (fun x => (f x : ℂ)) :=
  StrongCoupling.Analysis.Spectral.realInclusion_ae f

lemma hessianRealFieldInclusion_inner (f g : Lp ℝ 2 (volume : Measure ℝ³)) :
    ⟪hessianRealFieldInclusion f, hessianRealFieldInclusion g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) :=
  StrongCoupling.Analysis.Spectral.inner_realInclusion f g

lemma norm_hessianRealFieldInclusion (f : Lp ℝ 2 (volume : Measure ℝ³)) :
    ‖hessianRealFieldInclusion f‖ = ‖f‖ :=
  StrongCoupling.Analysis.Spectral.norm_realInclusion f

abbrev hessianRealFieldIsometry :
    Lp ℝ 2 (volume : Measure ℝ³) →ₗᵢ[ℝ] L²₃ :=
  StrongCoupling.Analysis.Spectral.realInclusionIsometry

lemma orthonormal_hessianRealFieldInclusion {ι : Type*}
    (e : ι → Lp ℝ 2 (volume : Measure ℝ³)) (he : Orthonormal ℝ e) :
    Orthonormal ℂ (fun j => hessianRealFieldInclusion (e j)) :=
  StrongCoupling.Analysis.Spectral.orthonormal_realInclusion e he

def hessianRealFiniteProjection
    (e : ℕ → Lp ℝ 2 (volume : Measure ℝ³)) (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure ℝ³)) :=
  ∑ j ∈ Finset.range N, ⟪e j, f⟫_ℝ • e j

/-- Real orthogonal projection commutes with the inclusion into the complex field space. -/
lemma hessianRealFieldInclusion_finiteProjection
    (e : ℕ → Lp ℝ 2 (volume : Measure ℝ³)) (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure ℝ³)) :
    hessianRealFieldInclusion (hessianRealFiniteProjection e N f) =
      ∑ j ∈ Finset.range N,
        ⟪hessianRealFieldInclusion (e j), hessianRealFieldInclusion f⟫_ℂ •
          hessianRealFieldInclusion (e j) := by
  unfold hessianRealFiniteProjection
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, hessianRealFieldInclusion_inner]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

/-- Every real-orthonormal field family satisfies the complex-kernel
column estimate, with precisely the same constant. -/
theorem hessianElectronResponse_real_finiteFamily_bound
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : ℝ³ → ℂ)
    (h1 : Integrable ψ (volume : Measure ℝ³))
    (h2 : MemLp ψ 2 (volume : Measure ℝ³))
    (h3 : MemLp ψ 3 (volume : Measure ℝ³))
    (c : ℝ) (hc : 0 < c)
    (hco : ∀ h : WeakSpace 1, h ∈ electronOrthogonal u →
      c * ‖h‖ ^ 2 ≤ electronForm u h) {n : ℕ}
    (e : Fin n → Lp ℝ 2 (volume : Measure ℝ³))
    (he : Orthonormal ℝ e) :
    (∑ j, electronForm u (hessianElectronResponse u hmass henergy r hr hpos hu
      ψ h3 (hessianRealFieldInclusion (e j)))) ≤
      (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  exact hessianElectronResponse_finiteFamily_bound u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc hco _ (orthonormal_hessianRealFieldInclusion e he)

end StrongCoupling.Pekar

end
