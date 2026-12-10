module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.EllipticTests
public import StrongCoupling.Analysis.Sobolev.Resolvent

/-!
# Identifying the Fourier multiplier in the weak equation

An inverse Fourier transform of a compact smooth function belongs to H².
Testing against these functions identifies the locally integrable residual almost
everywhere by the fundamental lemma of the calculus of variations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- The weak equation tested against functions of compact frequency support. -/
theorem weakLaplacianEquation_fourier_tests (μ : ℝ) (u f : L²₃)
    (hw : WeakLaplacianEquation μ u f) (φ : Test) :
    (∫ k, star ((physicalFourier ℝ³ ℂ) u k) *
      (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k)) =
        ∫ k, star ((physicalFourier ℝ³ ℂ) f k) * φ.val k := by
  obtain ⟨g, hg⟩ := exists_weakSpace_inverse_compactFourier 2 φ
  have hz : (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero 2)) =ᵐ[volume] φ.val := by
    rw [hg, LinearIsometryEquiv.apply_symm_apply]
    exact Test.toLp_ae 2 φ
  have hL : (physicalFourier ℝ³ ℂ) (ellipticTestOperator μ g) =ᵐ[volume]
      fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k := by
    filter_upwards [ellipticTestOperator_fourier_ae μ g, hz] with k hL hz
    rw [hL, hz]
  have he : ⟪(physicalFourier ℝ³ ℂ) u, (physicalFourier ℝ³ ℂ) (ellipticTestOperator μ g)⟫_ℂ =
      ⟪(physicalFourier ℝ³ ℂ) f, (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero 2))⟫_ℂ := by
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
    exact (weakLaplacianEquation_iff_sobolevTests μ u f).mp hw g
  rw [L2.inner_def, L2.inner_def] at he
  have hl : (∫ k, ⟪(physicalFourier ℝ³ ℂ) u k,
      (physicalFourier ℝ³ ℂ) (ellipticTestOperator μ g) k⟫_ℂ) =
      ∫ k, star ((physicalFourier ℝ³ ℂ) u k) * (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k) := by
    apply integral_congr_ae
    filter_upwards [hL] with k hk
    simp only [hk, RCLike.inner_apply', starRingEnd_apply]
  have hr : (∫ k, ⟪(physicalFourier ℝ³ ℂ) f k,
      (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero 2)) k⟫_ℂ) =
      ∫ k, star ((physicalFourier ℝ³ ℂ) f k) * φ.val k := by
    apply integral_congr_ae
    filter_upwards [hz] with k hk
    simp only [hk, RCLike.inner_apply', starRingEnd_apply]
  rw [hl, hr] at he
  exact he

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

def ellipticFourierResidual (μ : ℝ) (u f : L²₃)
    (k : ℝ³) : ℂ :=
  star ((physicalFourier ℝ³ ℂ) u k) * ((‖k‖ ^ 2 + μ : ℝ) : ℂ) -
    star ((physicalFourier ℝ³ ℂ) f k)

lemma locallyIntegrable_ellipticFourierResidual (μ : ℝ) (u f : L²₃) :
    LocallyIntegrable (ellipticFourierResidual μ u f) volume := by
  have hU : LocallyIntegrable (fun k => star ((physicalFourier ℝ³ ℂ) u k)) volume :=
    (Lp.memLp ((physicalFourier ℝ³ ℂ) u)).star.locallyIntegrable (by norm_num)
  have hV : LocallyIntegrable (fun k => star ((physicalFourier ℝ³ ℂ) f k)) volume :=
    (Lp.memLp ((physicalFourier ℝ³ ℂ) f)).star.locallyIntegrable (by norm_num)
  have hc : Continuous (fun k : ℝ³ => ((‖k‖ ^ 2 + μ : ℝ) : ℂ)) := by fun_prop
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact ((hU.integrableOn_isCompact hK).mul_continuousOn hc.continuousOn hK).sub
    (hV.integrableOn_isCompact hK)

lemma integrable_fourier_elliptic_test (μ : ℝ) (u : L²₃)
    (φ : Test) :
    Integrable (fun k => star ((physicalFourier ℝ³ ℂ) u k) *
      (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k)) volume := by
  have hU : LocallyIntegrable (fun k => star ((physicalFourier ℝ³ ℂ) u k)) volume :=
    (Lp.memLp ((physicalFourier ℝ³ ℂ) u)).star.locallyIntegrable (by norm_num)
  have hc : Continuous (fun k : ℝ³ =>
      ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k) := by fun_prop
  have hs : HasCompactSupport (fun k : ℝ³ =>
      ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k) := φ.property.mul_left
  simpa only [smul_eq_mul] using hU.integrable_smul_right_of_hasCompactSupport hc hs

lemma integrable_fourier_compact_test (u : L²₃) (φ : Test) :
    Integrable (fun k => star ((physicalFourier ℝ³ ℂ) u k) * φ.val k) volume := by
  have hU : LocallyIntegrable (fun k => star ((physicalFourier ℝ³ ℂ) u k)) volume :=
    (Lp.memLp ((physicalFourier ℝ³ ℂ) u)).star.locallyIntegrable (by norm_num)
  simpa only [smul_eq_mul] using
    hU.integrable_smul_right_of_hasCompactSupport φ.val.continuous φ.property

/-- The Fourier equation is derived from the compact-test weak PDE. -/
theorem weakLaplacianEquation_fourier_ae (μ : ℝ) (u f : L²₃)
    (hw : WeakLaplacianEquation μ u f) :
    (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) u k) =ᵐ[volume]
      (physicalFourier ℝ³ ℂ) f := by
  have hz : ∀ᵐ k ∂(volume : Measure ℝ³),
      ellipticFourierResidual μ u f k = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrable_ellipticFourierResidual μ u f)
    intro q hq hqs
    let φ : Test := Test.ofFunction
      (Complex.ofRealCLM ∘ q) (Complex.ofRealCLM.contDiff.comp hq)
        (hqs.comp_left (g := Complex.ofRealCLM) rfl)
    have he := weakLaplacianEquation_fourier_tests μ u f hw φ
    calc
      (∫ k, q k • ellipticFourierResidual μ u f k) =
          ∫ k, star ((physicalFourier ℝ³ ℂ) u k) *
            (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k) -
              star ((physicalFourier ℝ³ ℂ) f k) * φ.val k := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun k => by
          change (q k : ℂ) * (star ((physicalFourier ℝ³ ℂ) u k) *
            ((‖k‖ ^ 2 + μ : ℝ) : ℂ) - star ((physicalFourier ℝ³ ℂ) f k)) =
              star ((physicalFourier ℝ³ ℂ) u k) *
                (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * (q k : ℂ)) -
                  star ((physicalFourier ℝ³ ℂ) f k) * (q k : ℂ)
          ring)
      _ = (∫ k, star ((physicalFourier ℝ³ ℂ) u k) *
            (((‖k‖ ^ 2 + μ : ℝ) : ℂ) * φ.val k)) -
          ∫ k, star ((physicalFourier ℝ³ ℂ) f k) * φ.val k :=
        integral_sub (integrable_fourier_elliptic_test μ u φ) (integrable_fourier_compact_test f φ)
      _ = 0 := sub_eq_zero.mpr he
  filter_upwards [hz] with k hk
  change star ((physicalFourier ℝ³ ℂ) u k) * ((‖k‖ ^ 2 + μ : ℝ) : ℂ) -
    star ((physicalFourier ℝ³ ℂ) f k) = 0 at hk
  have hs := congrArg (fun z : ℂ => star z) (sub_eq_zero.mp hk)
  have hB : star (((‖k‖ ^ 2 + μ : ℝ) : ℂ)) = ((‖k‖ ^ 2 + μ : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul, star_star, hB] at hs
  simpa only [mul_comm] using hs

end StrongCoupling.Analysis.Sobolev

end
