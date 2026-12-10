module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Continuation
public import StrongCoupling.Classical.Hessian.Radial.Flux
public import StrongCoupling.Classical.Hessian.Radial.RadialEquation
public import StrongCoupling.Classical.Hessian.Radial.WeakEquation

/-!
# Triviality of the homogeneous radial equation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped ContDiff Interval InnerProductSpace
namespace StrongCoupling.Pekar

lemma radialHomogeneousVolterraTerm_pos_of_initial
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r)) r)
    (hv0 : 0 < v 0) {r : ℝ} (hr : 0 < r) :
    0 < radialHomogeneousVolterraTerm unitChoquardRadialProfile v r := by
  have hpos := radialHomogeneous_positive_of_initial v hv hflux hv0
  have hi : 0 < ∫ s in (0 : ℝ)..r,
      radialVolterraKernel r s * unitChoquardRadialProfile s * v s := by
    have hk : Continuous (radialVolterraKernel r) :=
      continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hk.mul unitChoquardRadialProfile_continuous).mul hv.continuous).intervalIntegrable 0 r)
    · intro s hs
      exact mul_pos (mul_pos (radialVolterraKernel_pos hr hs)
        (unitChoquardRadialProfile_pos s)) (hpos s hs.1.le)
    · exact hr
  exact mul_pos (mul_pos (by positivity) (unitChoquardRadialProfile_pos r)) hi

/-- The weak homogeneous equation and its derived classical flux
cannot have positive initial data. No strict pairing is assumed. -/
theorem radialHomogeneous_no_positive_initial
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (h : WeakSpace 1)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (v ‖x‖ : ℂ)))
    (f : L²₃)
    (hf : f =ᵐ[volume] (fun x => unitChoquardPotential x *
      h.val (MultiIndex.zero 1) x -
      (radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖ : ℂ)))
    (hweak : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) f)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r)) r)
    (hv0 : 0 < v 0) : False := by
  let W : ℝ³ → ℂ := fun x =>
    (radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖ : ℂ)
  have hW := unitChoquard_volterraTerm_memLp_two v hv.continuous h hh
  let w : L²₃ := hW.toLp W
  have hw : w =ᵐ[volume] W := hW.coeFn_toLp
  have hfw : f =ᵐ[volume] (fun x => unitChoquardPotential x *
      h.val (MultiIndex.zero 1) x - w x) := by
    filter_upwards [hf, hw] with x hx hy
    rw [hx, hy]
  have hz := unitChoquard_homogeneous_cross_test
    (h.val (MultiIndex.zero 1)) f w hfw hweak
  let Q : L²₃ := unitChoquard.val (MultiIndex.zero 1)
  let H : ℝ³ → ℝ := fun x => (⟪Q x, w x⟫_ℂ).re
  have hHi : Integrable H (volume : Measure ℝ³) := by
    have hi := (L2.integrable_inner (𝕜 := ℂ) Q w).re
    exact hi
  have hHpos : ∀ᵐ x ∂(volume : Measure ℝ³), 0 < H x := by
    filter_upwards [unitChoquard_zeroth_ae, hw,
      show ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 from ae_iff.mpr (by simp)]
      with x hx hy hxn
    change Q x = unitChoquardRepresentative x at hx
    have hWpos := radialHomogeneousVolterraTerm_pos_of_initial v hv hflux hv0
      (norm_pos_iff.mpr hxn)
    dsimp only [H]
    rw [hx, hy, unitChoquardRepresentative_radial_profile]
    change (⟪(unitChoquardRadialProfile ‖x‖ : ℂ),
      (radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖ : ℂ)⟫_ℂ).re > 0
    simp only [RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (unitChoquardRadialProfile_pos _) hWpos
  have hsupport : Function.support H =ᵐ[(volume : Measure ℝ³)] univ := by
    filter_upwards [hHpos] with x hx
    simp only [Function.mem_support, mem_univ, iff_true]
    exact hx.ne'
  have hIntegralPos : 0 < ∫ x, H x := by
    apply (integral_pos_iff_support_of_nonneg_ae (hHpos.mono (fun _ hx => hx.le)) hHi).mpr
    rw [measure_congr hsupport]
    exact isOpen_univ.measure_pos (volume : Measure ℝ³) univ_nonempty
  have hIntegralZero : (∫ x, H x) = 0 := by
    have he := integral_re (L2.integrable_inner (𝕜 := ℂ) Q w)
    change (∫ x, H x) = (∫ x, ⟪Q x, w x⟫_ℂ).re at he
    rw [← L2.inner_def] at he
    rw [hz] at he
    exact he
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped ContDiff Interval InnerProductSpace
namespace StrongCoupling.Pekar

private lemma homogeneous_term_neg (q v : ℝ → ℝ) (r : ℝ) :
    radialHomogeneousVolterraTerm q (fun s => -v s) r =
      -radialHomogeneousVolterraTerm q v r := by
  have he : (fun s => radialVolterraKernel r s * q s * (-v s)) =
      (fun s => -(radialVolterraKernel r s * q s * v s)) := by
    funext s
    ring
  unfold radialHomogeneousVolterraTerm
  rw [he, intervalIntegral.integral_neg]
  ring

/-- A smooth real radial H¹ solution of the homogeneous equation vanishes. -/
theorem radialHomogeneousKernel_trivial
    (P : ℝ³ → ℝ) (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : WeakSpace 1)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (f : L²₃)
    (hf : f =ᵐ[volume] (fun x => unitChoquardPotential x *
      h.val (MultiIndex.zero 1) x -
      (radialHomogeneousVolterraTerm unitChoquardRadialProfile (radialHomogeneousProfile P) ‖x‖ : ℂ)))
    (hweak : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) f) :
    (∀ x, P x = 0) ∧ h = 0 := by
  let v := radialHomogeneousProfile P
  have hv : ContDiff ℝ ∞ v := radialHomogeneousProfile_contDiff P hP
  have hradial : ∀ x, P x = v ‖x‖ := radialHomogeneousProfile_radial P hrad
  have hh' : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (v ‖x‖ : ℂ)) := by
    filter_upwards [hh] with x hx
    rw [hx, hradial x]
  have hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r)) r := by
    intro r hr
    exact radialHomogeneous_weak_flux P hP hrad h hh f hf hweak hr
  have hvzero : v 0 = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · let Pm : ℝ³ → ℝ := fun x => -P x
      let vm := radialHomogeneousProfile Pm
      have hPm : ContDiff ℝ ∞ Pm := hP.neg
      have hmr : ∀ x y, ‖x‖ = ‖y‖ → Pm x = Pm y := by
        intro x y hxy
        exact congrArg Neg.neg (hrad x y hxy)
      have hhm : (-h).val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (Pm x : ℂ)) := by
        filter_upwards [hh, Lp.coeFn_neg (h.val (MultiIndex.zero 1))] with x hx hn
        change (-h.val (MultiIndex.zero 1)) x = _
        rw [hn]
        change -(h.val (MultiIndex.zero 1) x) = (Pm x : ℂ)
        rw [hx]
        simp only [Pm, Complex.ofReal_neg]
      have hfm : (-f) =ᵐ[volume] (fun x => unitChoquardPotential x *
          (-h).val (MultiIndex.zero 1) x -
          (radialHomogeneousVolterraTerm unitChoquardRadialProfile vm ‖x‖ : ℂ)) := by
        filter_upwards [hf, Lp.coeFn_neg f, Lp.coeFn_neg (h.val (MultiIndex.zero 1))]
          with x hx hfn hhn
        rw [hfn]
        change -(f x) =
          unitChoquardPotential x * (-h.val (MultiIndex.zero 1)) x -
            (radialHomogeneousVolterraTerm unitChoquardRadialProfile (fun s => -v s) ‖x‖ : ℂ)
        rw [hhn]
        change -(f x) =
          unitChoquardPotential x * (-(h.val (MultiIndex.zero 1) x)) -
            (radialHomogeneousVolterraTerm unitChoquardRadialProfile (fun s => -v s) ‖x‖ : ℂ)
        rw [hx, homogeneous_term_neg, Complex.ofReal_neg]
        ring
      have hwm : WeakLaplacianEquation 1 ((-h).val (MultiIndex.zero 1)) (-f) := by
        intro φ
        change ⟪-(h.val (MultiIndex.zero 1)),
          ellipticTestOperator 1 (ofTest 2 φ)⟫_ℂ =
          ⟪-f, Test.toLp 2 φ⟫_ℂ
        rw [inner_neg_left, inner_neg_left, hweak φ]
      have hhm' : (-h).val (MultiIndex.zero 1) =ᵐ[volume]
          (fun x => (vm ‖x‖ : ℂ)) := by
        filter_upwards [hhm] with x hx
        rw [hx, radialHomogeneousProfile_radial Pm hmr x]
      exact radialHomogeneous_no_positive_initial vm (radialHomogeneousProfile_contDiff Pm hPm)
        (-h) hhm' (-f) hfm hwm
        (fun r hr => radialHomogeneous_weak_flux Pm hPm hmr (-h) hhm (-f) hfm hwm hr)
        (show 0 < vm 0 from neg_pos.mpr hneg)
    · exact radialHomogeneous_no_positive_initial v hv h hh' f hf hweak hflux hpos
  have haxis : Continuous (fun r : ℝ => r • axis 2) := by fun_prop
  have hV : Continuous (fun r : ℝ => (unitChoquardPotential (r • axis 2)).re) :=
    Complex.continuous_re.comp (unitChoquardPotential_continuous.comp haxis)
  have hzero : EqOn v (fun _ => 0) (Ici 0) := by
    apply radialHomogeneousVolterra_zero unitChoquardRadialProfile
      (fun r => (unitChoquardPotential (r • axis 2)).re) v
      unitChoquardRadialProfile_continuous hV hv.continuous hvzero
    intro r hr
    have hi := radialHomogeneous_integral_equation_of_flux v hv hflux hr
    simpa only [hvzero, zero_add] using hi
  have hPzero : ∀ x, P x = 0 := fun x => (hradial x).trans (hzero (norm_nonneg x))
  refine ⟨hPzero, ?_⟩
  apply weakSpace_zeroth_injective 1
  apply Lp.ext
  filter_upwards [hh] with x hx
  rw [hx, hPzero]
  simp

end StrongCoupling.Pekar

end
