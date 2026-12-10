module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.ProductRule
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Analysis.Sobolev.YukawaResolvent
public import StrongCoupling.Classical.Functional.Coercivity
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Hessian.Radial.DilationDomain

/-!
# Sobolev regularity of the linearized source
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
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

lemma unitChoquard_coefficient_memLp {m : ℕ} (β : MultiIndex m) :
    MemLp (coefficientDerivative β unitChoquardRepresentative) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (contDiff_coefficientDerivative β unitChoquardRepresentative_contDiff).continuous.aestronglyMeasurable).mpr
  simpa only [pow_zero, one_mul, coefficientDerivative] using
    integrable_unitChoquard_word_polynomial_moment β.word 0

def unitCoefficientClass {m : ℕ} (β : MultiIndex m) : L²₃ :=
  (unitChoquard_coefficient_memLp β).toLp
    (coefficientDerivative β unitChoquardRepresentative)

private lemma unit_coefficient_class_ae {m : ℕ} (β : MultiIndex m) :
    unitCoefficientClass β =ᵐ[volume] coefficientDerivative β unitChoquardRepresentative :=
  (unitChoquard_coefficient_memLp β).coeFn_toLp

private lemma unit_coefficient_direction_memLp {m : ℕ} (β : MultiIndex m) (j : Fin 3) :
    MemLp (fun x => fderiv ℝ (coefficientDerivative β unitChoquardRepresentative) x
      (axis j)) 2 volume := by
  have hc : Continuous (fun x => fderiv ℝ (coefficientDerivative β unitChoquardRepresentative) x
      (axis j)) :=
    ((contDiff_coefficientDerivative β unitChoquardRepresentative_contDiff).continuous_fderiv
      (by simp)).clm_apply continuous_const
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simpa only [pow_zero, one_mul, coordinateWordDerivative, List.map_cons,
    ContDiff.orderedDirectionalDerivative, coefficientDerivative] using
    integrable_unitChoquard_word_polynomial_moment (j :: β.word) 0

def unitOrderCoordinates (m : ℕ) : Ambient m :=
  WithLp.toLp 2 (fun β : MultiIndex m => unitCoefficientClass β)

lemma unitOrderCoordinates_mem (m : ℕ) : unitOrderCoordinates m ∈ weakGraph m := by
  apply mem_weakGraph_of_adjacent_identities
  intro β j horder φ
  have hD := unit_coefficient_direction_memLp β
  have hi := smooth_memLp_weakDerivative_inner
    (coefficientDerivative β unitChoquardRepresentative)
    (contDiff_coefficientDerivative β unitChoquardRepresentative_contDiff)
    (unitChoquard_coefficient_memLp β) hD j φ
  have hclass : unitCoefficientClass (β.increment j horder) =
      (hD j).toLp (fun x => fderiv ℝ (coefficientDerivative β unitChoquardRepresentative) x
        (axis j)) := by
    apply Lp.ext
    filter_upwards [unit_coefficient_class_ae (β.increment j horder), (hD j).coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact congrFun (coordinate_coefficientDerivative β unitChoquardRepresentative_contDiff j horder).symm x
  change ⟪Test.toLp 2 φ, unitCoefficientClass (β.increment j horder)⟫_ℂ =
    -⟪Test.toLp 2 (Test.coordinateDerivative j φ), unitCoefficientClass β⟫_ℂ
  rw [hclass]
  exact hi

/-- The same unit-Choquard function in the H^m graph. -/
def unitChoquardOrder (m : ℕ) : WeakSpace m :=
  ⟨unitOrderCoordinates m, unitOrderCoordinates_mem m⟩

lemma unitChoquardOrder_coordinate_ae {m : ℕ} (β : MultiIndex m) :
    (unitChoquardOrder m).val β =ᵐ[volume]
      coefficientDerivative β unitChoquardRepresentative :=
  unit_coefficient_class_ae β

lemma unitChoquardOrder_zeroth_ae (m : ℕ) :
    (unitChoquardOrder m).val (MultiIndex.zero m) =ᵐ[volume] unitChoquardRepresentative := by
  simpa only [coefficientDerivative_zero] using
    unitChoquardOrder_coordinate_ae (MultiIndex.zero m)

lemma unitChoquardOrder_zero (m : ℕ) :
    (unitChoquardOrder m).val (MultiIndex.zero m) =
      unitChoquard.val (MultiIndex.zero 1) :=
  Lp.ext ((unitChoquardOrder_zeroth_ae m).trans unitChoquard_zeroth_ae.symm)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ENNReal
namespace StrongCoupling.Pekar

private lemma unit_potential_memLp_top : MemLp unitChoquardPotential ∞ volume := by
  obtain ⟨B, hB, hb⟩ := exists_unitChoquardPotential_bound
  exact memLp_top_of_bound unitChoquardPotential_continuous.aestronglyMeasurable B
    (Eventually.of_forall hb)

def unitLinearizedCoulomb (h : WeakSpace 1) : ℝ³ → ℂ :=
  coulombPotential (fun y => (crossDensity unitChoquard h y : ℂ))

lemma unitLinearizedCoulomb_memLp_top (h : WeakSpace 1) :
    MemLp (unitLinearizedCoulomb h) ∞ volume :=
  coulombPotential_memLp_top (crossDensity_memLp_one unitChoquard h).ofReal
    (crossDensity_memLp_three unitChoquard h).ofReal

lemma unitLinearizedSource_memLp (h : WeakSpace 1) :
    MemLp (fun x => unitChoquardPotential x * h.val (MultiIndex.zero 1) x +
      (2 : ℂ) * (unitLinearizedCoulomb h x * unitChoquardRepresentative x)) 2 volume := by
  have hA : MemLp (fun x => unitChoquardPotential x * h.val (MultiIndex.zero 1) x) 2 volume :=
    unit_potential_memLp_top.mul (Lp.memLp _)
  have hB : MemLp (fun x => unitLinearizedCoulomb h x * unitChoquardRepresentative x) 2 volume :=
    (unitLinearizedCoulomb_memLp_top h).mul unitChoquardRepresentative_memLp_two
  exact hA.add (hB.const_mul (2 : ℂ))

/-- The exact L² right side of (−Δ+1)h=Vh+2Q C(Qh) for real h. -/
def unitLinearizedSource (h : WeakSpace 1) : L²₃ :=
  (unitLinearizedSource_memLp h).toLp (fun x =>
    unitChoquardPotential x * h.val (MultiIndex.zero 1) x +
      (2 : ℂ) * (unitLinearizedCoulomb h x * unitChoquardRepresentative x))

lemma unitLinearizedSource_ae (h : WeakSpace 1) :
    unitLinearizedSource h =ᵐ[volume] (fun x =>
      unitChoquardPotential x * h.val (MultiIndex.zero 1) x +
        (2 : ℂ) * (unitLinearizedCoulomb h x * unitChoquardRepresentative x)) :=
  (unitLinearizedSource_memLp h).coeFn_toLp

lemma unitLinearizedCoulomb_eq_real (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (x : ℝ³) :
    unitLinearizedCoulomb h x = coulombPotential
      (fun y => unitChoquardRepresentative y * h.val (MultiIndex.zero 1) y) x := by
  unfold unitLinearizedCoulomb coulombPotential
  apply integral_congr_ae
  filter_upwards [unitChoquard_zeroth_ae, hr] with y hq hy
  apply congrArg (fun z : ℂ => (‖x - y‖⁻¹ : ℂ) * z)
  change ((star (unitChoquard.val (MultiIndex.zero 1) y) *
    h.val (MultiIndex.zero 1) y).re : ℂ) = _
  rw [hq, unitChoquardRepresentative_radial_profile]
  have hs : star (unitChoquardRadialProfile ‖y‖ : ℂ) =
      (unitChoquardRadialProfile ‖y‖ : ℂ) := by simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hs]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, hy, zero_mul, mul_zero, add_zero]

/-- The weak equation implies H² regularity. -/
theorem exists_sobolev_two_of_unit_linearized_weak
    (h : WeakSpace 1)
    (hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (unitLinearizedSource h)) :
    ∃ g : WeakSpace 2,
      g.val (MultiIndex.zero 2) = h.val (MultiIndex.zero 1) := by
  have he := yukawaInverse_unique 1 (by norm_num) (unitLinearizedSource h)
    (h.val (MultiIndex.zero 1)) hw
  obtain ⟨g, hg⟩ := yukawaInverse_mem_sobolev 1 (by norm_num) (unitLinearizedSource h)
  exact ⟨g, hg.trans he.symm⟩

end StrongCoupling.Pekar

end
