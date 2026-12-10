module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.DilationPotential
public import StrongCoupling.Classical.Hessian.Radial.Response
public import StrongCoupling.Classical.Hessian.Radial.Triviality

/-!
# Eliminating the rank-one term for a smooth radial null vector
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
open scoped ContDiff Interval
namespace StrongCoupling.Pekar

private lemma direction_const (F : ℝ³ → ℂ) (hF : ContDiff ℝ ∞ F)
    (c : ℂ) (x v : ℝ³) :
    fderiv ℝ (fun y => c * F y) x v = c * fderiv ℝ F x v := by
  have hd := (((hF.differentiable (by simp)) x).hasFDerivAt).const_smul c
  have he := congrArg (fun T : ℝ³ →L[ℝ] ℂ => T v) hd.fderiv
  exact he

private lemma direction_sub (F G : ℝ³ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (c : ℂ)
    (x v : ℝ³) :
    fderiv ℝ (fun y => F y - c * G y) x v =
      fderiv ℝ F x v - c * fderiv ℝ G x v := by
  have hd := (((hF.differentiable (by simp)) x).hasFDerivAt).sub
    ((((hG.differentiable (by simp)) x).hasFDerivAt).const_smul c)
  have he := congrArg (fun T : ℝ³ →L[ℝ] ℂ => T v) hd.fderiv
  exact he

private lemma lap_const (F : ℝ³ → ℂ) (hF : ContDiff ℝ ∞ F)
    (c : ℂ) (x : ℝ³) :
    spatialClassicalLaplacian (fun y => c * F y) x = c * spatialClassicalLaplacian F x := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ F) := (contDiff_infty_iff_fderiv.mp hF).2
  have he (j : Fin 3) : (fun y => fderiv ℝ (fun z => c * F z) y (axis j)) =
      (fun y => c * fderiv ℝ F y (axis j)) :=
    funext (fun y => direction_const F hF c y (axis j))
  unfold spatialClassicalLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he, direction_const _ (hdf.clm_apply contDiff_const)]

private lemma lap_sub (F G : ℝ³ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (c : ℂ)
    (x : ℝ³) :
    spatialClassicalLaplacian (fun y => F y - c * G y) x =
      spatialClassicalLaplacian F x - c * spatialClassicalLaplacian G x := by
  have hdF := (contDiff_infty_iff_fderiv.mp hF).2
  have hdG := (contDiff_infty_iff_fderiv.mp hG).2
  have he (j : Fin 3) : (fun y => fderiv ℝ (fun z => F z - c * G z) y (axis j)) =
      (fun y => fderiv ℝ F y (axis j) - c * fderiv ℝ G y (axis j)) :=
    funext (fun y => direction_sub F G hF hG c y (axis j))
  unfold spatialClassicalLaplacian
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he, direction_sub _ _ (hdF.clm_apply contDiff_const) (hdG.clm_apply contDiff_const)]

lemma radialHomogeneousVolterraTerm_sub_const (q v w : ℝ → ℝ)
    (hq : Continuous q) (hv : Continuous v) (hw : Continuous w) (c r : ℝ) :
    radialHomogeneousVolterraTerm q (fun s => v s - c * w s) r =
      radialHomogeneousVolterraTerm q v r - c * radialHomogeneousVolterraTerm q w r := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have h₁ : IntervalIntegrable (fun s => radialVolterraKernel r s * q s * v s) volume 0 r :=
    ((hk.mul hq).mul hv).intervalIntegrable 0 r
  have h₂ : IntervalIntegrable (fun s => c * (radialVolterraKernel r s * q s * w s)) volume 0 r :=
    (((hk.mul hq).mul hw).const_mul c).intervalIntegrable 0 r
  have he : (fun s => radialVolterraKernel r s * q s * (v s - c * w s)) =
      (fun s => radialVolterraKernel r s * q s * v s - c * (radialVolterraKernel r s * q s * w s)) := by
    funext s
    ring
  unfold radialHomogeneousVolterraTerm
  rw [he, intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul]
  ring

lemma unitHomogeneousExpression_sub_const (P S : ℝ³ → ℝ)
    (hP : ContDiff ℝ ∞ P) (hS : ContDiff ℝ ∞ S) (c : ℝ) (x : ℝ³) :
    unitHomogeneousExpression (fun y => P y - c * S y) x =
      unitHomogeneousExpression P x - (c : ℂ) * unitHomogeneousExpression S x := by
  have hcast : (fun y => ((P y - c * S y : ℝ) : ℂ)) =
      (fun y => (P y : ℂ) - (c : ℂ) * (S y : ℂ)) := by
    funext y
    push_cast
    rfl
  have hp : radialHomogeneousProfile (fun y => P y - c * S y) =
      fun r => radialHomogeneousProfile P r - c * radialHomogeneousProfile S r := rfl
  have hPC : ContDiff ℝ ∞ (fun y => (P y : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hSC : ContDiff ℝ ∞ (fun y => (S y : ℂ)) := Complex.ofRealCLM.contDiff.comp hS
  have hLap := lap_sub (fun y => (P y : ℂ)) (fun y => (S y : ℂ)) hPC hSC (c : ℂ) x
  unfold unitHomogeneousExpression
  rw [hcast, hLap, hp,
    radialHomogeneousVolterraTerm_sub_const _ _ _ unitChoquardRadialProfile_continuous
      (radialHomogeneousProfile_contDiff P hP).continuous (radialHomogeneousProfile_contDiff S hS).continuous]
  push_cast
  ring

lemma unitLinearizedExpression_const_mul (P : ℝ³ → ℝ)
    (hP : ContDiff ℝ ∞ P) (c : ℝ) (x : ℝ³) :
    unitLinearizedExpression (fun y => c * P y) x =
      (c : ℂ) * unitLinearizedExpression P x := by
  have hcast : (fun y => ((c * P y : ℝ) : ℂ)) =
      (fun y => (c : ℂ) * (P y : ℂ)) := by
    funext y
    exact Complex.ofReal_mul _ _
  have hC : coulombPotential (fun y => unitChoquardRepresentative y * ((c * P y : ℝ) : ℂ)) x =
      (c : ℂ) * coulombPotential (fun y => unitChoquardRepresentative y * (P y : ℂ)) x := by
    unfold coulombPotential
    have he : (fun y : ℝ³ => (‖x - y‖⁻¹ : ℂ) *
        (unitChoquardRepresentative y * ((c * P y : ℝ) : ℂ))) =
        (fun y => (c : ℂ) * ((‖x - y‖⁻¹ : ℂ) * (unitChoquardRepresentative y * (P y : ℂ)))) := by
      funext y
      rw [Complex.ofReal_mul]
      ring
    rw [he, integral_const_mul]
  have hPC : ContDiff ℝ ∞ (fun y => (P y : ℂ)) := Complex.ofRealCLM.contDiff.comp hP
  have hLap := lap_const (fun y => (P y : ℂ)) hPC (c : ℂ) x
  unfold unitLinearizedExpression
  rw [hcast, hLap, hC]
  push_cast
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff ENNReal
namespace StrongCoupling.Pekar

theorem radialHomogeneous_zero_of_classical
    (P : ℝ³ → ℝ) (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : WeakSpace 1)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (hzero : ∀ x, unitHomogeneousExpression P x = 0) :
    (∀ x, P x = 0) ∧ h = 0 := by
  let v := radialHomogeneousProfile P
  have hh' : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (v ‖x‖ : ℂ)) := by
    filter_upwards [hh] with x hx
    rw [hx, radialHomogeneousProfile_radial P hrad x]
  have hW : MemLp (fun x : ℝ³ =>
      (radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖ : ℂ)) 2 volume :=
    unitChoquard_volterraTerm_memLp_two v (radialHomogeneousProfile_contDiff P hP).continuous h hh'
  obtain ⟨B, hB, hb⟩ := exists_unitChoquardPotential_bound
  have hV : MemLp unitChoquardPotential ∞ volume :=
    memLp_top_of_bound unitChoquardPotential_continuous.aestronglyMeasurable B
      (Eventually.of_forall hb)
  let F : ℝ³ → ℂ := fun x => unitChoquardPotential x *
    h.val (MultiIndex.zero 1) x -
      (radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖ : ℂ)
  have hF : MemLp F 2 volume := by
    have hp : MemLp (fun x => unitChoquardPotential x *
        h.val (MultiIndex.zero 1) x) 2 volume := hV.mul (Lp.memLp _)
    exact hp.sub hW
  let f : L²₃ := hF.toLp F
  have hf : f =ᵐ[volume] F := hF.coeFn_toLp
  have hfc : f =ᵐ[volume] (fun x => unitChoquardPotential x * (P x : ℂ) -
      (radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖ : ℂ)) := by
    filter_upwards [hf, hh] with x hx hy
    rw [hx]
    dsimp only [F]
    rw [hy]
  have hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) f := by
    apply weakLaplacianEquation_of_classical 1 _ f (fun x => (P x : ℂ)) _
      (Complex.ofRealCLM.contDiff.comp hP) hh hfc
    intro x
    have he := hzero x
    unfold unitHomogeneousExpression at he
    simp only [Complex.ofReal_one, one_mul]
    linear_combination he
  exact radialHomogeneousKernel_trivial P hP hrad h hh f hf hw

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped ContDiff
namespace StrongCoupling.Pekar

private lemma dilation_real_radial (x y : ℝ³) (hxy : ‖x‖ = ‖y‖) :
    unitDilationRealRepresentative x = unitDilationRealRepresentative y := by
  rw [unitDilationRealRepresentative_radial, unitDilationRealRepresentative_radial, hxy]

lemma unitDilation_spatial_sigma :
    radialHomogeneousSigma (radialHomogeneousProfile unitDilationRealRepresentative) =
      (unitChoquardPotential 0).re := by
  have he : radialHomogeneousSigma (radialHomogeneousProfile unitDilationRealRepresentative) =
      radialHomogeneousSigma unitDilationRadialProfile := by
    unfold radialHomogeneousSigma
    apply congrArg (fun a : ℝ => 4 * Real.pi * a)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hprof : radialHomogeneousProfile unitDilationRealRepresentative r =
        unitDilationRadialProfile r := by
      unfold radialHomogeneousProfile
      rw [unitDilationRealRepresentative_radial, norm_smul, Real.norm_of_nonneg hr.le,
        axis_norm, mul_one]
    rw [hprof]
  exact he.trans unitDilationRadialProfile_sigma.2

lemma unitDilation_homogeneous_response (x : ℝ³) :
    unitHomogeneousExpression unitDilationRealRepresentative x =
      (2 : ℂ) * (((unitChoquardPotential 0).re - 1 : ℝ) : ℂ) *
        unitChoquardRepresentative x := by
  have h := (unitLinearized_rank_one unitDilationRealRepresentative
    unitDilationRealRepresentative_contDiff dilation_real_radial
    unitDilationSobolev unitDilationSobolev_real_ae).2 x
  rw [unitDilation_linearized_spatial, unitDilation_spatial_sigma] at h
  simp only [Complex.real_smul] at h
  push_cast at h ⊢
  linear_combination -h

/-- An H¹ vector with a smooth real radial representative solving L₊v = 0 vanishes. -/
theorem unitLinearized_smooth_radial_kernel_trivial
    (P : ℝ³ → ℝ) (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : WeakSpace 1)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (hkernel : ∀ x, unitLinearizedExpression P x = 0) :
    (∀ x, P x = 0) ∧ h = 0 := by
  let S := unitDilationRealRepresentative
  let d : ℝ := (unitChoquardPotential 0).re - 1
  let σ : ℝ := radialHomogeneousSigma (radialHomogeneousProfile P)
  let c : ℝ := σ / d
  have hd : 0 < d := sub_pos.mpr unitChoquardPotential_zero_gt_one
  have hc : c * d = σ := div_mul_cancel₀ σ hd.ne'
  have hcC : (c : ℂ) * (d : ℂ) = (σ : ℂ) := by exact_mod_cast hc
  have hLP (x : ℝ³) :
      unitHomogeneousExpression P x = (2 : ℂ) * (σ : ℂ) * unitChoquardRepresentative x := by
    have he := (unitLinearized_rank_one P hP hrad h hh).2 x
    rw [hkernel x] at he
    simp only [Complex.real_smul] at he
    push_cast at he
    linear_combination -he
  let A : ℝ³ → ℝ := fun x => P x - c * S x
  let a : WeakSpace 1 := h - (c : ℂ) • unitDilationSobolev
  have hA : ContDiff ℝ ∞ A := hP.sub (contDiff_const.mul unitDilationRealRepresentative_contDiff)
  have hAr : ∀ x y, ‖x‖ = ‖y‖ → A x = A y := by
    intro x y hxy
    dsimp only [A]
    rw [hrad x y hxy]
    change P y - c * unitDilationRealRepresentative x =
      P y - c * unitDilationRealRepresentative y
    rw [dilation_real_radial x y hxy]
  have ha : a.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (A x : ℂ)) := by
    have he : a.val (MultiIndex.zero 1) = h.val (MultiIndex.zero 1) -
        (c : ℂ) • unitDilationSobolev.val (MultiIndex.zero 1) := rfl
    rw [he]
    filter_upwards [Lp.coeFn_sub (h.val (MultiIndex.zero 1))
        ((c : ℂ) • unitDilationSobolev.val (MultiIndex.zero 1)),
      Lp.coeFn_smul (c : ℂ) (unitDilationSobolev.val (MultiIndex.zero 1)), hh,
      unitDilationSobolev_real_ae] with x hsub hsmul hx hy
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx, hy]
    change (P x : ℂ) - (c : ℂ) * (S x : ℂ) = ((P x - c * S x : ℝ) : ℂ)
    push_cast
    rfl
  have hzero : ∀ x, unitHomogeneousExpression A x = 0 := by
    intro x
    rw [unitHomogeneousExpression_sub_const P S hP
      unitDilationRealRepresentative_contDiff c, hLP, unitDilation_homogeneous_response]
    change (2 : ℂ) * (σ : ℂ) * unitChoquardRepresentative x -
      (c : ℂ) * ((2 : ℂ) * (d : ℂ) * unitChoquardRepresentative x) = 0
    calc
      _ = (2 : ℂ) * ((σ : ℂ) - (c : ℂ) * (d : ℂ)) * unitChoquardRepresentative x := by ring
      _ = 0 := by rw [hcC, sub_self]; ring
  have hAzero := (radialHomogeneous_zero_of_classical A hA hAr a ha hzero).1
  have hPeq : P = fun x => c * S x := by
    funext x
    have he := hAzero x
    change P x - c * S x = 0 at he
    linarith
  have hc0 : c = 0 := by
    have he := hkernel (0 : ℝ³)
    rw [hPeq, unitLinearizedExpression_const_mul S unitDilationRealRepresentative_contDiff c,
      unitDilation_linearized_spatial] at he
    have hm : (c : ℂ) * ((-2 : ℂ) * unitChoquardRepresentative 0) =
        ((-2 * c : ℝ) : ℂ) * unitChoquardRepresentative 0 := by push_cast; ring
    rw [hm] at he
    have hr := congrArg Complex.re he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
    nlinarith [unitChoquardRepresentative_re_pos (0 : ℝ³)]
  have hPzero : ∀ x, P x = 0 := by
    intro x
    rw [hPeq, hc0]
    change 0 * S x = 0
    exact zero_mul _
  refine ⟨hPzero, ?_⟩
  apply weakSpace_zeroth_injective 1
  apply Lp.ext
  filter_upwards [hh] with x hx
  rw [hx, hPzero]
  simp

end StrongCoupling.Pekar

end
