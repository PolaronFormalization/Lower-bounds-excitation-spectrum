module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.EllipticEquation
public import StrongCoupling.Analysis.Sobolev.Resolvent

/-!
# Regularity and uniqueness for the weak shifted Laplacian

For μ > 0 a solution of (−Δ + μ)u = f in L² gains two derivatives over f.
The multiplier determines the solution uniquely.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

/-- Positivity of mu permits division in the derived Fourier equation. -/
theorem weakLaplacianEquation_fourier_resolvent (μ : ℝ) (hμ : 0 < μ)
    (u f : L²₃) (hw : WeakLaplacianEquation μ u f) :
    (physicalFourier ℝ³ ℂ) u =ᵐ[volume]
      fun k => (physicalFourier ℝ³ ℂ) f k / ((‖k‖ ^ 2 + μ : ℝ) : ℂ) := by
  filter_upwards [weakLaplacianEquation_fourier_ae μ u f hw] with k hk
  have hd : ((‖k‖ ^ 2 + μ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖k‖) hμ))
  apply (eq_div_iff hd).mpr
  exact (mul_comm _ _).trans hk

/-- The resolvent estimate for the Hᵐ⁺² norm of a weak solution. -/
theorem exists_weakSpace_of_weakLaplacianEquation {m : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (u : L²₃) (f : WeakSpace m)
    (hw : WeakLaplacianEquation μ u (f.val (MultiIndex.zero m))) :
    ∃ g : WeakSpace (m + 2),
      g.val (MultiIndex.zero (m + 2)) = u ∧
      ‖g‖ ≤ resolventGainConstant m μ * ‖f‖ :=
  exists_weakSpace_of_fourier_resolvent μ hμ u f
    (weakLaplacianEquation_fourier_ae μ u (f.val (MultiIndex.zero m)) hw)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

theorem weakLaplacianEquation_of_fourier_ae (μ : ℝ) (u f : L²₃)
    (heq : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) u k)
      =ᵐ[volume] (physicalFourier ℝ³ ℂ) f) :
    WeakLaplacianEquation μ u f := by
  intro φ
  have hL := ellipticTestOperator_fourier_ae μ (ofTest 2 φ)
  rw [ofTest_zeroth] at hL
  rw [← (physicalFourier ℝ³ ℂ).inner_map_map u
    (ellipticTestOperator μ (ofTest 2 φ)),
    ← (physicalFourier ℝ³ ℂ).inner_map_map f (Test.toLp 2 φ),
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heq, hL] with k hk hL
  rw [hL]
  simp only [RCLike.inner_apply', starRingEnd_apply]
  have hs : star (((‖k‖ ^ 2 + μ : ℝ) : ℂ)) = (((‖k‖ ^ 2 + μ : ℝ) : ℂ)) :=
    RCLike.conj_ofReal _
  rw [← hk, star_mul, hs]
  ring

theorem weakLaplacianEquation_iff_fourier_ae (μ : ℝ) (u f : L²₃) :
    WeakLaplacianEquation μ u f ↔
      (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) u k)
        =ᵐ[volume] (physicalFourier ℝ³ ℂ) f :=
  ⟨weakLaplacianEquation_fourier_ae μ u f, weakLaplacianEquation_of_fourier_ae μ u f⟩

theorem weakLaplacianEquation_unique {μ : ℝ} (hμ : 0 < μ)
    {u v f : L²₃} (hu : WeakLaplacianEquation μ u f)
    (hv : WeakLaplacianEquation μ v f) : u = v := by
  apply (physicalFourier ℝ³ ℂ).injective
  apply Lp.ext
  exact (weakLaplacianEquation_fourier_resolvent μ hμ u f hu).trans
    (EventuallyEq.symm (weakLaplacianEquation_fourier_resolvent μ hμ v f hv))

end StrongCoupling.Analysis.Sobolev

end
