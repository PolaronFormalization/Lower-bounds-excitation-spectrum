module

public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Density
public import StrongCoupling.Classical.Hessian.Radial.Flux
public import StrongCoupling.Classical.Hessian.Radial.Profile

/-!
# The linearized equation in a normal direction

Differentiate the classical equation along the coordinate axes and combine the
equations linearly in an arbitrary normal direction.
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
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

private lemma unit_potential_differentiable : Differentiable ℝ unitChoquardPotential := by
  have hc := coulombPotential_contDiff_of_sobolev unitChoquardSquareDensity
    unitChoquardSquareDensity_integrable unitChoquardSquareDensity_memLp_three
  rw [unitChoquardSquareDensity_potential] at hc
  exact hc.differentiable (by norm_num)

lemma unitChoquard_differentiated_equation (j : Fin 3)
    (x : ℝ³) :
    -spatialClassicalLaplacian (fun y => fderiv ℝ unitChoquardRepresentative y
      (axis j)) x + fderiv ℝ unitChoquardRepresentative x (axis j) =
      unitChoquardPotential x * fderiv ℝ unitChoquardRepresentative x (axis j) -
        (2 : ℂ) * (unitLinearizedCoulomb
          (halfSpaceModeSobolev (axis j)) x * unitChoquardRepresentative x) := by
  have hLap : ContDiff ℝ ∞ (spatialClassicalLaplacian unitChoquardRepresentative) :=
    ContDiff.sum (fun k _ => unitChoquard_word_contDiff [k, k])
  have hQ := ((unitChoquardRepresentative_contDiff.differentiable (by simp)) x).hasFDerivAt
  have hleft := (((hLap.differentiable (by simp)) x).hasFDerivAt.neg).add hQ
  have hright := (unit_potential_differentiable x).hasFDerivAt.mul hQ
  have heq : (fun y => -spatialClassicalLaplacian unitChoquardRepresentative y +
      unitChoquardRepresentative y) =
      (fun y => unitChoquardPotential y * unitChoquardRepresentative y) := by
    funext y
    exact unitChoquard_classical_equation y
  have hL := hleft.fderiv
  have hR := hright.fderiv
  change fderiv ℝ (fun y => -spatialClassicalLaplacian unitChoquardRepresentative y +
    unitChoquardRepresentative y) x = _ at hL
  change fderiv ℝ (fun y => unitChoquardPotential y *
    unitChoquardRepresentative y) x = _ at hR
  have hd := congrArg (fun F : ℝ³ → ℂ => fderiv ℝ F x (axis j)) heq
  rw [hL, hR] at hd
  change -fderiv ℝ (spatialClassicalLaplacian unitChoquardRepresentative) x (axis j) +
    fderiv ℝ unitChoquardRepresentative x (axis j) =
      unitChoquardPotential x * fderiv ℝ unitChoquardRepresentative x (axis j) +
      unitChoquardRepresentative x * fderiv ℝ unitChoquardPotential x (axis j) at hd
  rw [unitChoquard_laplacian_directional_comm,
    unitChoquardPotential_directional_axis] at hd
  linear_combination hd

theorem halfSpaceMode_axis_weak_equation (j : Fin 3) :
    WeakLaplacianEquation 1
      ((halfSpaceModeSobolev (axis j)).val (MultiIndex.zero 1))
      (unitLinearizedSource (halfSpaceModeSobolev (axis j))) := by
  let h := halfSpaceModeSobolev (axis j)
  let P : ℝ³ → ℂ := fun x =>
    fderiv ℝ unitChoquardRepresentative x (axis j)
  let F : ℝ³ → ℂ := fun x => unitChoquardPotential x * P x -
    (2 : ℂ) * (unitLinearizedCoulomb h x * unitChoquardRepresentative x)
  have hP : ContDiff ℝ ∞ P := unitChoquard_word_contDiff [j]
  have hu : (-h.val (MultiIndex.zero 1)) =ᵐ[volume] P := by
    filter_upwards [Lp.coeFn_neg (h.val (MultiIndex.zero 1)),
      halfSpaceModeSobolev_zeroth_ae (axis j)] with x hn hx
    rw [hn]
    simp only [Pi.neg_apply]
    rw [hx]
    exact neg_neg _
  have hf : (-unitLinearizedSource h) =ᵐ[volume] F := by
    filter_upwards [Lp.coeFn_neg (unitLinearizedSource h), unitLinearizedSource_ae h,
      halfSpaceModeSobolev_zeroth_ae (axis j)] with x hn hs hx
    rw [hn]
    simp only [Pi.neg_apply]
    rw [hs, hx]
    dsimp only [F, P]
    ring
  have hw := weakLaplacianEquation_of_classical 1 (-h.val (MultiIndex.zero 1))
    (-unitLinearizedSource h) P F hP hu hf (fun x => by
      simpa only [Complex.ofReal_one, one_mul] using unitChoquard_differentiated_equation j x)
  intro φ
  have ht := hw φ
  simp only [inner_neg_left] at ht
  exact neg_inj.mp ht

end StrongCoupling.Pekar

end

section

open scoped ContDiff
namespace StrongCoupling.Pekar

theorem halfSpaceMode_axis_data (j : Fin 3) :
    halfSpaceSobolevRestriction (axis j)
        (halfSpaceModeSobolev (axis j)) ∈
          halfSpaceZeroBoundaryGraph (axis j) ∧
      WeakLaplacianEquation 1
        ((halfSpaceModeSobolev (axis j)).val
          (MultiIndex.zero 1))
        (unitLinearizedSource
          (halfSpaceModeSobolev (axis j))) ∧
      ContDiff ℝ ∞ (halfSpaceModeRepresentative (axis j)) ∧
      (∀ x ∈ positiveNormalHalfSpace (axis j),
        0 < (halfSpaceModeRepresentative (axis j) x).re) := by
  refine ⟨halfSpaceModeSobolev_mem_zeroBoundary _ (axis_norm j),
    halfSpaceMode_axis_weak_equation j,
    halfSpaceModeRepresentative_contDiff _, ?_⟩
  intro x hx
  exact halfSpaceModeRepresentative_pos _ hx

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

private lemma crossDensity_add_ae (u h k : WeakSpace 1) :
    crossDensity u (h + k) =ᵐ[volume]
      (fun x => crossDensity u h x + crossDensity u k x) := by
  filter_upwards [Lp.coeFn_add (h.val (MultiIndex.zero 1))
    (k.val (MultiIndex.zero 1))] with x hx
  change (h + k).val (MultiIndex.zero 1) x =
    h.val (MultiIndex.zero 1) x + k.val (MultiIndex.zero 1) x at hx
  simp only [crossDensity, hx, mul_add, Complex.add_re]

lemma unitLinearizedCoulomb_add (h k : WeakSpace 1)
    (x : ℝ³) :
    unitLinearizedCoulomb (h + k) x =
      unitLinearizedCoulomb h x + unitLinearizedCoulomb k x := by
  unfold unitLinearizedCoulomb coulombPotential
  have hae : (fun y => (‖x - y‖⁻¹ : ℂ) *
      (crossDensity unitChoquard (h + k) y : ℂ)) =ᵐ[volume]
      (fun y => (‖x - y‖⁻¹ : ℂ) *
        (crossDensity unitChoquard h y : ℂ) +
        (‖x - y‖⁻¹ : ℂ) *
        (crossDensity unitChoquard k y : ℂ)) := by
    filter_upwards [crossDensity_add_ae unitChoquard h k] with y hy
    rw [hy]
    push_cast
    ring
  rw [integral_congr_ae hae]
  exact integral_add
    (integrable_coulombPotential
      (crossDensity_memLp_one unitChoquard h).ofReal
      (crossDensity_memLp_three unitChoquard h).ofReal x)
    (integrable_coulombPotential
      (crossDensity_memLp_one unitChoquard k).ofReal
      (crossDensity_memLp_three unitChoquard k).ofReal x)

lemma unitLinearizedCoulomb_real_smul (t : ℝ) (h : WeakSpace 1)
    (x : ℝ³) :
    unitLinearizedCoulomb (t • h) x =
      (t : ℂ) * unitLinearizedCoulomb h x := by
  unfold unitLinearizedCoulomb coulombPotential
  have hae : (fun y => (‖x - y‖⁻¹ : ℂ) *
      (crossDensity unitChoquard (t • h) y : ℂ)) =ᵐ[volume]
      (fun y => (t : ℂ) * ((‖x - y‖⁻¹ : ℂ) *
        (crossDensity unitChoquard h y : ℂ))) := by
    filter_upwards [crossDensity_real_smul_right_ae t unitChoquard h]
      with y hy
    rw [hy]
    push_cast
    ring
  rw [integral_congr_ae hae]
  exact integral_const_mul _ _

lemma halfSpaceModeSobolev_eq_axis_sum (n : ℝ³) :
    halfSpaceModeSobolev n =
      ∑ j : Fin 3, (n j : ℝ) • halfSpaceModeSobolev (axis j) := by
  apply weakSpace_zeroth_injective 1
  change (halfSpaceModeSobolev n).val (MultiIndex.zero 1) =
    (∑ j : Fin 3, (n j : ℝ) •
      halfSpaceModeSobolev (axis j)).val (MultiIndex.zero 1)
  apply Lp.ext
  have hsum : (∑ j : Fin 3, (n j : ℝ) •
      halfSpaceModeSobolev (axis j)).val (MultiIndex.zero 1) =
      ∑ j : Fin 3, (n j : ℝ) •
        (halfSpaceModeSobolev (axis j)).val
          (MultiIndex.zero 1) := by
    change coordinate 1 (MultiIndex.zero 1)
      (∑ j : Fin 3, (n j : ℝ) •
        halfSpaceModeSobolev (axis j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ContinuousLinearMap.map_smul_of_tower]
    rfl
  rw [hsum]
  filter_upwards [halfSpaceModeSobolev_zeroth_ae n,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 =>
      (n j : ℝ) • (halfSpaceModeSobolev (axis j)).val
        (MultiIndex.zero 1)),
    ae_all_iff.mpr (fun j : Fin 3 => Lp.coeFn_smul (n j : ℝ)
      ((halfSpaceModeSobolev (axis j)).val
        (MultiIndex.zero 1))),
    ae_all_iff.mpr (fun j : Fin 3 =>
      halfSpaceModeSobolev_zeroth_ae (axis j))]
      with x hx hs hc hd
  rw [hx, hs]
  simp only [Pi.smul_apply] at hc ⊢
  simp_rw [hc, hd]
  have hn : (∑ j : Fin 3, n j • axis j) = n := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr n
  calc
    -fderiv ℝ unitChoquardRepresentative x n =
      -fderiv ℝ unitChoquardRepresentative x
        (∑ j : Fin 3, n j • axis j) :=
          congrArg (fun v : ℝ³ =>
            -fderiv ℝ unitChoquardRepresentative x v) hn.symm
    _ = _ := by
      rw [map_sum]
      simp only [map_smul, Complex.real_smul]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma linearizedSource_add (h k : WeakSpace 1) :
    unitLinearizedSource (h + k) =
      unitLinearizedSource h + unitLinearizedSource k := by
  apply Lp.ext
  filter_upwards [unitLinearizedSource_ae (h + k),
    unitLinearizedSource_ae h, unitLinearizedSource_ae k,
    Lp.coeFn_add (unitLinearizedSource h) (unitLinearizedSource k),
    Lp.coeFn_add (h.val (MultiIndex.zero 1))
      (k.val (MultiIndex.zero 1))] with x hsum hh hk hadd hval
  rw [hsum, hadd]
  simp only [Pi.add_apply]
  rw [hh, hk]
  change (h + k).val (MultiIndex.zero 1) x =
    h.val (MultiIndex.zero 1) x + k.val (MultiIndex.zero 1) x at hval
  rw [hval, unitLinearizedCoulomb_add]
  ring

private lemma linearizedSource_real_smul (t : ℝ) (h : WeakSpace 1) :
    unitLinearizedSource (t • h) = t • unitLinearizedSource h := by
  apply Lp.ext
  filter_upwards [unitLinearizedSource_ae (t • h),
    unitLinearizedSource_ae h,
    Lp.coeFn_smul t (unitLinearizedSource h),
    Lp.coeFn_smul t (h.val (MultiIndex.zero 1))]
      with x hsum hh hs hval
  rw [hsum, hs]
  simp only [Pi.smul_apply]
  rw [hh]
  change (t • h).val (MultiIndex.zero 1) x =
    t • h.val (MultiIndex.zero 1) x at hval
  rw [hval, unitLinearizedCoulomb_real_smul]
  simp only [Complex.real_smul]
  ring

private lemma linearizedSource_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (h : ι → WeakSpace 1) :
    unitLinearizedSource (∑ i ∈ s, h i) =
      ∑ i ∈ s, unitLinearizedSource (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply Lp.ext
      filter_upwards [unitLinearizedSource_ae 0] with x hx
      simpa [unitLinearizedCoulomb, coulombPotential,
        crossDensity] using hx
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [linearizedSource_add, ih]

private lemma weakEquation_add {u v f g : L²₃}
    (hu : WeakLaplacianEquation 1 u f)
    (hv : WeakLaplacianEquation 1 v g) :
    WeakLaplacianEquation 1 (u + v) (f + g) := by
  intro φ
  rw [inner_add_left, inner_add_left, hu φ, hv φ]

private lemma weakEquation_real_smul (t : ℝ) {u f : L²₃}
    (hu : WeakLaplacianEquation 1 u f) :
    WeakLaplacianEquation 1 (t • u) (t • f) := by
  intro φ
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    hu φ]

private lemma weakEquation_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u f : ι → L²₃)
    (hw : ∀ i ∈ s, WeakLaplacianEquation 1 (u i) (f i)) :
    WeakLaplacianEquation 1 (∑ i ∈ s, u i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WeakLaplacianEquation]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact weakEquation_add (hw a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)))

theorem halfSpaceMode_normal_weak_equation (n : ℝ³) :
    WeakLaplacianEquation 1
      ((halfSpaceModeSobolev n).val (MultiIndex.zero 1))
      (unitLinearizedSource (halfSpaceModeSobolev n)) := by
  rw [halfSpaceModeSobolev_eq_axis_sum]
  have hsource : unitLinearizedSource
      (∑ j : Fin 3, (n j : ℝ) • halfSpaceModeSobolev (axis j)) =
      ∑ j : Fin 3, (n j : ℝ) •
        unitLinearizedSource (halfSpaceModeSobolev (axis j)) := by
    rw [linearizedSource_sum]
    simp only [linearizedSource_real_smul]
  rw [hsource]
  have hcoord : (∑ j : Fin 3,
      (n j : ℝ) • halfSpaceModeSobolev (axis j)).val
        (MultiIndex.zero 1) =
      ∑ j : Fin 3, (n j : ℝ) •
        (halfSpaceModeSobolev (axis j)).val
          (MultiIndex.zero 1) := by
    change coordinate 1 (MultiIndex.zero 1)
      (∑ j : Fin 3, (n j : ℝ) •
        halfSpaceModeSobolev (axis j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ContinuousLinearMap.map_smul_of_tower]
    rfl
  rw [hcoord]
  apply weakEquation_sum Finset.univ
  · intro j _
    exact weakEquation_real_smul (n j) (halfSpaceMode_axis_weak_equation j)

theorem halfSpaceMode_normal_domain_and_weak_equation
    (n : ℝ³) (hn : ‖n‖ = 1) :
    halfSpaceSobolevRestriction n (halfSpaceModeSobolev n) ∈
        halfSpaceZeroBoundaryGraph n ∧
      WeakLaplacianEquation 1
        ((halfSpaceModeSobolev n).val (MultiIndex.zero 1))
        (unitLinearizedSource (halfSpaceModeSobolev n)) :=
  ⟨halfSpaceModeSobolev_mem_zeroBoundary n hn,
    halfSpaceMode_normal_weak_equation n⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceMode_classical_equation
    (n : ℝ³) (x : ℝ³) :
    -spatialClassicalLaplacian (halfSpaceModeRepresentative n) x +
        halfSpaceModeRepresentative n x =
      unitChoquardPotential x * halfSpaceModeRepresentative n x +
        (2 : ℂ) * (unitLinearizedCoulomb (halfSpaceModeSobolev n) x *
          unitChoquardRepresentative x) := by
  let h := halfSpaceModeSobolev n
  let P := halfSpaceModeRepresentative n
  let F : ℝ³ → ℂ := fun y =>
    unitChoquardPotential y * P y +
      (2 : ℂ) * (unitLinearizedCoulomb h y * unitChoquardRepresentative y)
  have hC : Continuous (unitLinearizedCoulomb h) :=
    (coulombPotential_continuous_vanishes
      (crossDensity_memLp_one unitChoquard h).ofReal
      (crossDensity_memLp_three unitChoquard h).ofReal).1
  have hF : Continuous F :=
    (unitChoquardPotential_continuous.mul
      (halfSpaceModeRepresentative_contDiff n).continuous).add
      (continuous_const.mul (hC.mul
        unitChoquardRepresentative_contDiff.continuous))
  have hu : h.val (MultiIndex.zero 1) =ᵐ[volume] P :=
    halfSpaceModeSobolev_zeroth_ae n
  have hf : unitLinearizedSource h =ᵐ[volume] F := by
    filter_upwards [unitLinearizedSource_ae h, hu] with y hs hp
    rw [hs, hp]
  have he := classicalLaplacian_eq_of_weak 1
    (h.val (MultiIndex.zero 1)) (unitLinearizedSource h)
    P F (halfSpaceModeRepresentative_contDiff n) hF hu hf
    (halfSpaceMode_normal_weak_equation n) x
  simpa only [Complex.ofReal_one, one_mul] using he

end StrongCoupling.Pekar

end
