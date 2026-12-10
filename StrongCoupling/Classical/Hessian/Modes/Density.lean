module

public import StrongCoupling.Analysis.Riesz.Compatibility
public import StrongCoupling.Analysis.Sobolev.CoulombRegularity
public import StrongCoupling.Analysis.Sobolev.FourierCoordinates
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Representatives
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Profile
public import StrongCoupling.Classical.Hessian.Radial.Linearization
public import StrongCoupling.Classical.Regularity.Potential
public import StrongCoupling.Analysis.Sobolev.Products
public import StrongCoupling.Classical.Uniqueness.Laplacian

/-!
# Differentiating the potential of the Choquard profile

Differentiate the squared density in Sobolev coordinates and identify the induced
derivative of its Coulomb potential.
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

def unitChoquardSquareDensity : WeakSpace 3 :=
  product (by norm_num) (unitChoquardOrder 3) (unitChoquardOrder 3)

def unitChoquardSquareFirstIndex (j : Fin 3) : MultiIndex 3 :=
  (MultiIndex.zero 3).increment j (by
    simp [MultiIndex.degree, MultiIndex.zero])

lemma unitChoquardSquareDensity_zeroth_ae :
    unitChoquardSquareDensity.val (MultiIndex.zero 3) =ᵐ[volume]
      (fun x => unitChoquardRepresentative x * unitChoquardRepresentative x) := by
  filter_upwards [product_zeroth_ae (by norm_num : 2 ≤ 3)
    (unitChoquardOrder 3) (unitChoquardOrder 3),
    unitChoquardOrder_zeroth_ae 3] with x hx hq
  unfold unitChoquardSquareDensity
  rw [hx, hq]

lemma unitChoquardSquareDensity_first_ae (j : Fin 3) :
    unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j) =ᵐ[volume]
      (fun x => (2 : ℂ) * unitChoquardRepresentative x *
        fderiv ℝ unitChoquardRepresentative x (axis j)) := by
  have hword : (unitChoquardSquareFirstIndex j).word = [j] := by
    fin_cases j <;> simp [unitChoquardSquareFirstIndex, MultiIndex.word,
      MultiIndex.increment, MultiIndex.zero]
  have hdegree : (unitChoquardSquareFirstIndex j).degree ≤ 1 := by
    rw [← (unitChoquardSquareFirstIndex j).word_length, hword]
    norm_num
  have hrep : classicalRepresentative unitChoquardSquareDensity =
      (fun x => unitChoquardRepresentative x * unitChoquardRepresentative x) :=
    continuous_eq_of_ae_eq_volume
      (classicalRepresentative_contDiff (r := 1) unitChoquardSquareDensity).continuous
      (unitChoquardRepresentative_contDiff.continuous.mul
        unitChoquardRepresentative_contDiff.continuous)
      ((classicalRepresentative_ae (r := 1) unitChoquardSquareDensity).trans
        unitChoquardSquareDensity_zeroth_ae)
  have hd := (classicalRepresentative_derivative (r := 1)
    unitChoquardSquareDensity (unitChoquardSquareFirstIndex j) hdegree).2.2
  rw [hrep, hword] at hd
  filter_upwards [hd] with x hx
  rw [← hx]
  change fderiv ℝ (fun y => unitChoquardRepresentative y *
    unitChoquardRepresentative y) x (axis j) = _
  have hQ := ((unitChoquardRepresentative_contDiff.differentiable (by simp)) x).hasFDerivAt
  have hp := hQ.mul hQ
  change HasFDerivAt (fun y => unitChoquardRepresentative y *
    unitChoquardRepresentative y) _ x at hp
  rw [hp.fderiv]
  change unitChoquardRepresentative x *
      fderiv ℝ unitChoquardRepresentative x (axis j) +
    unitChoquardRepresentative x * fderiv ℝ unitChoquardRepresentative x (axis j) =
      (2 : ℂ) * unitChoquardRepresentative x *
        fderiv ℝ unitChoquardRepresentative x (axis j)
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

lemma unitChoquardSquareDensity_density_ae :
    unitChoquardSquareDensity.val (MultiIndex.zero 3) =ᵐ[volume]
      (fun x => (electronDensity unitChoquard x : ℂ)) := by
  apply product_square_eq_coulombDensity (by norm_num)
    unitChoquard (unitChoquardOrder 3) (unitChoquardOrder_zero 3)
  filter_upwards [unitChoquard_zeroth_ae] with x hx
  rw [hx]
  exact unitChoquardRepresentative_im x

lemma unitChoquardSquareDensity_integrable :
    Integrable (unitChoquardSquareDensity.val (MultiIndex.zero 3)) volume := by
  apply memLp_one_iff_integrable.mp
  exact (memLp_congr_ae unitChoquardSquareDensity_density_ae).mpr
    (memLp_electronDensity_one unitChoquard).ofReal

lemma unitChoquardSquareDensity_memLp_three :
    MemLp (unitChoquardSquareDensity.val (MultiIndex.zero 3)) 3 volume :=
  (memLp_congr_ae unitChoquardSquareDensity_density_ae).mpr
    (memLp_electronDensity_three unitChoquard).ofReal

lemma unitChoquardSquareDensity_first_cross_ae (j : Fin 3) :
    unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j) =ᵐ[volume]
      (fun x => (-2 : ℂ) * (crossDensity unitChoquard
        (halfSpaceModeSobolev (axis j)) x : ℂ)) := by
  filter_upwards [unitChoquardSquareDensity_first_ae j,
    unitChoquard_zeroth_ae,
    halfSpaceModeSobolev_zeroth_ae (axis j)] with x hd hq hp
  rw [hd]
  unfold crossDensity
  rw [hq, hp]
  have hs : star (unitChoquardRepresentative x) = unitChoquardRepresentative x := by
    apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im,
      unitChoquardRepresentative_im, neg_zero]
  have hi : (unitChoquardRepresentative x *
      halfSpaceModeRepresentative (axis j) x).im = 0 := by
    simp only [Complex.mul_im, unitChoquardRepresentative_im,
      halfSpaceModeRepresentative_im, mul_zero, zero_mul, add_zero]
  have hc : (((unitChoquardRepresentative x *
      halfSpaceModeRepresentative (axis j) x).re : ℝ) : ℂ) =
      unitChoquardRepresentative x * halfSpaceModeRepresentative (axis j) x := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hi.symm
  rw [hs]
  change (2 : ℂ) * unitChoquardRepresentative x *
      fderiv ℝ unitChoquardRepresentative x (axis j) =
    (-2 : ℂ) * ((unitChoquardRepresentative x *
      halfSpaceModeRepresentative (axis j) x).re : ℂ)
  rw [hc]
  unfold halfSpaceModeRepresentative
  ring

lemma unitChoquardSquareDensity_first_integrable (j : Fin 3) :
    Integrable (unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j)) volume := by
  apply memLp_one_iff_integrable.mp
  exact (memLp_congr_ae (unitChoquardSquareDensity_first_cross_ae j)).mpr
    ((crossDensity_memLp_one unitChoquard
      (halfSpaceModeSobolev (axis j))).ofReal.const_mul (-2 : ℂ))

lemma unitChoquardSquareDensity_first_memLp_three (j : Fin 3) :
    MemLp (unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j)) 3 volume :=
  (memLp_congr_ae (unitChoquardSquareDensity_first_cross_ae j)).mpr
    ((crossDensity_memLp_three unitChoquard
      (halfSpaceModeSobolev (axis j))).ofReal.const_mul (-2 : ℂ))

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

private lemma inverse_integral_real_smul (c : ℝ)
    (f : ℝ³ → ℂ) (x : ℝ³) :
    inverseFourierIntegral (fun k => c • f k) x = c • inverseFourierIntegral f x := by
  unfold inverseFourierIntegral fourierIntegral
  have he (k : ℝ³) :
      fourierPhase (-x) k • (c • f k) = c • (fourierPhase (-x) k • f k) := smul_comm _ _ _
  simp_rw [he, MeasureTheory.integral_smul]
  exact smul_comm _ _ _

/-- A weak derivative commutes with the Coulomb potential when both densities satisfy
the required integrability conditions. -/
theorem coulombPotential_coordinate_eq_coordinatePotential {m : ℕ}
    (g : WeakSpace m) (β : MultiIndex m)
    (h1 : Integrable (g.val (MultiIndex.zero m)) volume)
    (h3 : MemLp (g.val (MultiIndex.zero m)) 3 volume)
    (hd1 : Integrable (g.val β) volume) (hd3 : MemLp (g.val β) 3 volume) :
    coordinateWordDerivative β.word (coulombPotential (g.val (MultiIndex.zero m))) =
      coulombPotential (g.val β) := by
  have hF : fourierIntegral (g.val β) =ᵐ[volume] (fun k =>
      fourierMonomial β k * fourierIntegral (g.val (MultiIndex.zero m)) k) := by
    have hdF := fourierIntegral_compat (g.val β) hd1 (Lp.memLp _)
    have hzF := fourierIntegral_compat (g.val (MultiIndex.zero m)) h1 (Lp.memLp _)
    simp only [Lp.toLp_coeFn] at hdF hzF
    filter_upwards [hdF, hzF,
      weakSpace_fourier_ae g β] with k hd hzero hgraph
    rw [hd, hzero]
    exact hgraph
  rw [coulombPotential_coordinateWordDerivative g h1 h3 β]
  funext x
  rw [coulombPotential_eq_fourierInvIntegral (g.val β) hd1 (Lp.memLp _) hd3 x,
    ← inverse_integral_real_smul]
  unfold inverseFourierIntegral fourierIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [hF] with k hk
  unfold fourierIntegral at hk
  rw [hk]
  apply congrArg (fun z : ℂ => fourierPhase (-x) k • z)
  simp only [Complex.real_smul]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

lemma unitChoquardSquareDensity_potential :
    coulombPotential (unitChoquardSquareDensity.val (MultiIndex.zero 3)) =
      unitChoquardPotential := by
  funext x
  unfold unitChoquardPotential coulombPotential
  apply integral_congr_ae
  filter_upwards [unitChoquardSquareDensity_zeroth_ae] with y hy
  apply congrArg (fun z : ℂ => (‖x - y‖⁻¹ : ℂ) * z)
  rw [hy, unitChoquardRepresentative_radial_profile]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (unitChoquardRadialProfile_pos _), pow_two]

lemma unitChoquardPotential_directional_axis (j : Fin 3)
    (x : ℝ³) :
    fderiv ℝ unitChoquardPotential x (axis j) =
      (-2 : ℂ) * unitLinearizedCoulomb
        (halfSpaceModeSobolev (axis j)) x := by
  have hword : (unitChoquardSquareFirstIndex j).word = [j] := by
    fin_cases j <;> simp [unitChoquardSquareFirstIndex, MultiIndex.word,
      MultiIndex.increment, MultiIndex.zero]
  have he := coulombPotential_coordinate_eq_coordinatePotential unitChoquardSquareDensity
    (unitChoquardSquareFirstIndex j) unitChoquardSquareDensity_integrable
    unitChoquardSquareDensity_memLp_three (unitChoquardSquareDensity_first_integrable j)
    (unitChoquardSquareDensity_first_memLp_three j)
  rw [unitChoquardSquareDensity_potential, hword] at he
  have hx := congrFun he x
  change fderiv ℝ unitChoquardPotential x (axis j) =
    coulombPotential (unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j)) x at hx
  rw [hx]
  unfold unitLinearizedCoulomb coulombPotential
  have hI : (∫ y, (‖x-y‖⁻¹ : ℂ) *
      unitChoquardSquareDensity.val (unitChoquardSquareFirstIndex j) y) =
      ∫ y, (-2 : ℂ) * ((‖x-y‖⁻¹ : ℂ) *
        (crossDensity unitChoquard
          (halfSpaceModeSobolev (axis j)) y : ℂ)) := by
    apply integral_congr_ae
    filter_upwards [unitChoquardSquareDensity_first_cross_ae j] with y hy
    rw [hy]
    ring
  rw [hI, integral_const_mul]

end StrongCoupling.Pekar

end

section

open scoped ContDiff
namespace StrongCoupling.Pekar

lemma unitChoquard_laplacian_directional_comm (j : Fin 3)
    (x : ℝ³) :
    fderiv ℝ (spatialClassicalLaplacian unitChoquardRepresentative) x (axis j) =
      spatialClassicalLaplacian (fun y =>
        fderiv ℝ unitChoquardRepresentative y (axis j)) x := by
  have hdiff (k : Fin 3) : DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun z => fderiv ℝ unitChoquardRepresentative z
        (axis k)) y (axis k)) x :=
    ((unitChoquard_word_contDiff [k, k]).differentiable (by simp)) x
  unfold spatialClassicalLaplacian
  rw [fderiv_fun_sum (fun k _ => hdiff k)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  have hp : ([j, k, k] : List (Fin 3)).Perm [k, k, j] := by
    exact (List.perm_append_comm : ([j] ++ [k, k] : List (Fin 3)).Perm ([k, k] ++ [j]))
  have he := coordinateWordDerivative_perm hp
    (unitChoquardRepresentative_contDiff.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp))
    (by simp : ([j, k, k] : List (Fin 3)).length ≤ 3)
  exact congrFun he x

end StrongCoupling.Pekar

end
