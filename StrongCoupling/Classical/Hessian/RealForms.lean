module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Duality
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Riesz.Polarization
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.ChainRule
public import StrongCoupling.Analysis.Sobolev.Dilation
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Electron.EnergySpace
public import StrongCoupling.Classical.Electron.GroundState
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Radial.Composition
public import StrongCoupling.Classical.Hessian.Radial.Profile
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Hessian.Variations.Quadratic

/-!
# Real and imaginary tangent directions of the energy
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
open scoped NNReal
namespace StrongCoupling.Pekar

theorem exists_tangentChart_real_part (g : WeakSpace 1) :
    ∃ h : RealWeakSpace 1, ∀ β : MultiIndex 1,
      h.val β =ᵐ[volume] (fun x => ((g.val β x).re : ℂ)) := by
  let F : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hbound (z : ℂ) : ‖fderiv ℝ F z‖ ≤ (‖F‖₊ : ℝ) := by
    have he : fderiv ℝ F z = F := F.hasFDerivAt.fderiv
    rw [he]
    exact le_rfl
  obtain ⟨v, hv₀, hv₁⟩ := exists_smoothComposition F F.contDiff (map_zero F) ‖F‖₊ hbound g
  have hv : ∀ β : MultiIndex 1,
      v.val β =ᵐ[volume] (fun x => ((g.val β x).re : ℂ)) := by
    intro β
    obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
    cases o with
    | none => exact hv₀
    | some j =>
      filter_upwards [hv₁ j] with x hx
      have he : fderiv ℝ F (g.val (MultiIndex.zero 1) x) = F :=
        F.hasFDerivAt.fderiv
      rw [he] at hx
      exact hx
  have hmem : v.val ∈ realWeakGraph 1 := by
    apply (mem_realWeakGraph_iff v.val).mpr
    refine ⟨v.property, ?_⟩
    intro β
    apply Lp.ext
    filter_upwards [l2Conjugation_ae (v.val β), hv β] with x hx hr
    rw [hx, hr]
    simp
  exact ⟨⟨v.val, hmem⟩, hv⟩

theorem exists_tangentChart_imag_part (g : WeakSpace 1) :
    ∃ k : RealWeakSpace 1, ∀ β : MultiIndex 1,
      k.val β =ᵐ[volume] (fun x => ((g.val β x).im : ℂ)) := by
  obtain ⟨k, hk⟩ := exists_tangentChart_real_part ((-Complex.I) • g)
  refine ⟨k, ?_⟩
  intro β
  filter_upwards [hk β, Lp.coeFn_smul (-Complex.I) (g.val β)] with x hx hs
  simp only [Pi.smul_apply] at hs
  change k.val β x = ((((-Complex.I) • g.val β) x).re : ℂ) at hx
  rw [hs] at hx
  simpa [smul_eq_mul, Complex.mul_re] using hx

/-- The graph decomposition, with all original coordinates represented. -/
theorem exists_tangentChart_real_imag (g : WeakSpace 1) :
    ∃ h k : RealWeakSpace 1,
      g = RealWeakSpace.toComplex h + Complex.I • RealWeakSpace.toComplex k ∧
      (∀ β : MultiIndex 1, h.val β =ᵐ[volume] (fun x => ((g.val β x).re : ℂ))) ∧
      (∀ β : MultiIndex 1, k.val β =ᵐ[volume] (fun x => ((g.val β x).im : ℂ))) := by
  obtain ⟨h, hh⟩ := exists_tangentChart_real_part g
  obtain ⟨k, hk⟩ := exists_tangentChart_imag_part g
  refine ⟨h, k, ?_, hh, hk⟩
  apply weakSpace_zeroth_injective 1
  change g.val (MultiIndex.zero 1) = h.val (MultiIndex.zero 1) +
    Complex.I • k.val (MultiIndex.zero 1)
  apply Lp.ext
  filter_upwards [hh (MultiIndex.zero 1), hk (MultiIndex.zero 1),
    Lp.coeFn_add (h.val (MultiIndex.zero 1)) (Complex.I • k.val (MultiIndex.zero 1)),
    Lp.coeFn_smul Complex.I (k.val (MultiIndex.zero 1))] with x hx hy ha hs
  simp only [Pi.add_apply, Pi.smul_apply] at ha hs
  rw [ha, hs, hx, hy]
  change g.val (MultiIndex.zero 1) x =
    ((g.val (MultiIndex.zero 1) x).re : ℂ) +
      Complex.I * ((g.val (MultiIndex.zero 1) x).im : ℂ)
  simpa only [mul_comm] using (Complex.re_add_im (g.val (MultiIndex.zero 1) x)).symm

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma dilation_fixed_conjugation (a : ℝ) (ha : 0 < a)
    (u : L²₃) (hu : ∀ᵐ x ∂volume, (u x).im = 0) :
    l2Conjugation (dilation a ha u) = dilation a ha u := by
  apply Lp.ext
  have hr := (Measure.quasiMeasurePreserving_smul
    (volume : Measure ℝ³) (inv_ne_zero ha.ne')).ae hu
  filter_upwards [l2Conjugation_ae (dilation a ha u),
    dilation_ae a ha u, hr] with x hc hd hx
  rw [hc]
  change star (dilation a ha u x) = dilation a ha u x
  rw [hd]
  change star ((dilationAmplitude ℝ³ a : ℂ) • u (a⁻¹ • x)) =
    (dilationAmplitude ℝ³ a : ℂ) • u (a⁻¹ • x)
  apply Complex.ext <;>
    simp [smul_eq_mul, Complex.mul_im, hx]

lemma dilation_mem_realGraph (a : ℝ) (ha : 0 < a)
    (g : RealWeakSpace 1) :
    (dilate a ha (RealWeakSpace.toComplex g)).val ∈
      realWeakGraph 1 := by
  apply (mem_realWeakGraph_iff _).mpr
  refine ⟨(dilate a ha (RealWeakSpace.toComplex g)).property, ?_⟩
  intro β
  have hfix (γ : MultiIndex 1) := dilation_fixed_conjugation a ha
    (g.val γ) (RealWeakSpace.coordinate_ae_real g γ)
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    change l2Conjugation
      ((dilate a ha (RealWeakSpace.toComplex g)).val (MultiIndex.zero 1)) =
      (dilate a ha (RealWeakSpace.toComplex g)).val (MultiIndex.zero 1)
    rw [dilate_zeroth]
    exact hfix _
  | some j =>
    change l2Conjugation
      ((dilate a ha (RealWeakSpace.toComplex g)).val (firstIndex j)) =
      (dilate a ha (RealWeakSpace.toComplex g)).val (firstIndex j)
    rw [dilate_first, map_smul]
    exact congrArg (fun v : L²₃ => a⁻¹ • v) (hfix _)

/-- Existing unitary L² dilation on the real H¹ graph. -/
def realDilation (a : ℝ) (ha : 0 < a)
    (g : RealWeakSpace 1) : RealWeakSpace 1 :=
  ⟨(dilate a ha (RealWeakSpace.toComplex g)).val,
    dilation_mem_realGraph a ha g⟩

@[simp] theorem realDilation_toComplex (a : ℝ) (ha : 0 < a)
    (g : RealWeakSpace 1) :
    RealWeakSpace.toComplex (realDilation a ha g) =
      dilate a ha (RealWeakSpace.toComplex g) := rfl

private lemma dilation_real_smul (a : ℝ) (ha : 0 < a)
    (c : ℝ) (g : WeakSpace 1) :
    dilate a ha (c • g) = c • dilate a ha g := by
  apply weakSpace_zeroth_injective 1
  simp only [dilate_zeroth]
  have hcoord (v : WeakSpace 1) :
      (c • v).val (MultiIndex.zero 1) =
        c • v.val (MultiIndex.zero 1) :=
    (coordinate 1 (MultiIndex.zero 1)).map_smul_of_tower c v
  rw [hcoord, hcoord, dilate_zeroth]
  exact (dilation (V := ℝ³) (H := ℂ) a ha).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower
    c (g.val (MultiIndex.zero 1))

@[simp] theorem realDilation_smul (a : ℝ) (ha : 0 < a)
    (c : ℝ) (g : RealWeakSpace 1) :
    realDilation a ha (c • g) = c • realDilation a ha g := by
  apply Subtype.ext
  change (dilate a ha (c • RealWeakSpace.toComplex g)).val =
    (c • dilate a ha (RealWeakSpace.toComplex g)).val
  exact congrArg (fun v : WeakSpace 1 => v.val) (dilation_real_smul a ha c
    (RealWeakSpace.toComplex g))

@[simp] theorem realDilation_inverse (a : ℝ) (ha : 0 < a)
    (g : RealWeakSpace 1) :
    realDilation a ha (realDilation a⁻¹ (inv_pos.mpr ha) g) = g := by
  apply Subtype.ext
  change (dilate a ha (dilate a⁻¹ (inv_pos.mpr ha)
    (RealWeakSpace.toComplex g))).val = (RealWeakSpace.toComplex g).val
  exact congrArg (fun v : WeakSpace 1 => v.val) (dilate_inverse a ha
    (RealWeakSpace.toComplex g))

/-- The literal amplitude converting ψ to Q in the linearized direction. -/
def unitLinearizedTransportFactor : ℝ :=
  unitChoquardAmplitude / dilationAmplitude ℝ³ unitChoquardScale

lemma unitLinearizedTransportFactor_pos : 0 < unitLinearizedTransportFactor := by
  exact div_pos unitChoquardAmplitude_pos
    (Real.rpow_pos_of_pos unitChoquardScale_pos _)

/-- The same amplitude and length transport used to define Q, on real tests. -/
def unitLinearizedTransport (h : RealWeakSpace 1) : RealWeakSpace 1 :=
  unitLinearizedTransportFactor •
    realDilation unitChoquardScale unitChoquardScale_pos h

/-- Explicit inverse, ensuring that the normalized weak tests exhaust H¹. -/
def unitLinearizedTransportInverse (h : RealWeakSpace 1) : RealWeakSpace 1 :=
  unitLinearizedTransportFactor⁻¹ •
    realDilation unitChoquardScale⁻¹ (inv_pos.mpr unitChoquardScale_pos) h

theorem unitLinearizedTransport_left_inverse :
    Function.LeftInverse unitLinearizedTransportInverse unitLinearizedTransport := by
  intro h
  unfold unitLinearizedTransportInverse unitLinearizedTransport
  rw [realDilation_smul, smul_smul,
    inv_mul_cancel₀ unitLinearizedTransportFactor_pos.ne', one_smul]
  simpa only [inv_inv] using realDilation_inverse unitChoquardScale⁻¹
    (inv_pos.mpr unitChoquardScale_pos) h

theorem unitLinearizedTransport_right_inverse :
    Function.RightInverse unitLinearizedTransportInverse unitLinearizedTransport := by
  intro h
  unfold unitLinearizedTransportInverse unitLinearizedTransport
  rw [realDilation_smul, smul_smul,
    mul_inv_cancel₀ unitLinearizedTransportFactor_pos.ne', one_smul,
    realDilation_inverse]

theorem unitLinearizedTransport_bijective : Function.Bijective unitLinearizedTransport :=
  ⟨unitLinearizedTransport_left_inverse.injective,
    unitLinearizedTransport_right_inverse.surjective⟩

/-- The reference really is sent to the chosen normalized profile. -/
theorem unitLinearizedTransport_reference :
    RealWeakSpace.toComplex (unitLinearizedTransport centeredRealMinimizer) =
      unitChoquard := by
  apply Subtype.ext
  rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

/-- The physical real L₊ form on the H¹ graph: electron form minus
S* S, with S h = 2 I₁(ψ h). -/
def physicalLinearizedRealForm (h k : RealWeakSpace 1) : ℝ :=
  (electronSesq centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy (RealWeakSpace.toComplex h)
      (RealWeakSpace.toComplex k)).re -
  4 * (⟪crossDensityField centeredMinimizer (RealWeakSpace.toComplex h),
    crossDensityField centeredMinimizer (RealWeakSpace.toComplex k)⟫_ℂ).re

/-- No independent quadratic form is postulated by the physical definition. -/
theorem physicalLinearizedRealForm_self (h : RealWeakSpace 1) :
    physicalLinearizedRealForm h h = quadraticForm (RealWeakSpace.toComplex h) := by
  let f := crossDensityField centeredMinimizer (RealWeakSpace.toComplex h)
  have hh := norm_sq_eq_re_inner (𝕜 := ℂ) f
  change ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re at hh
  unfold physicalLinearizedRealForm quadraticForm
  rw [electronSesq_re_self, quarticLinearField_norm]
  change electronForm centeredMinimizer (RealWeakSpace.toComplex h) -
    4 * (⟪f, f⟫_ℂ).re =
    electronForm centeredMinimizer (RealWeakSpace.toComplex h) - (2 * ‖f‖) ^ 2
  rw [← hh]
  ring

/-- Exact mixed Coulomb coefficient of the nonlocal physical Hessian. -/
theorem physicalLinearizedRealForm_coulomb (h k : RealWeakSpace 1) :
    physicalLinearizedRealForm h k =
      (electronSesq centeredMinimizer centeredMinimizer_mass
        centeredMinimizer_energy (RealWeakSpace.toComplex h)
          (RealWeakSpace.toComplex k)).re -
      (1 / Real.pi) * coulombPairing
        (crossDensity centeredMinimizer (RealWeakSpace.toComplex h))
        (crossDensity centeredMinimizer (RealWeakSpace.toComplex k)) := by
  have hc := inner_densityValue
    (crossDensity_memLp_one centeredMinimizer (RealWeakSpace.toComplex h))
    (crossDensity_memLp_three centeredMinimizer (RealWeakSpace.toComplex h))
    (crossDensity_memLp_one centeredMinimizer (RealWeakSpace.toComplex k))
    (crossDensity_memLp_three centeredMinimizer (RealWeakSpace.toComplex k))
  unfold physicalLinearizedRealForm crossDensityField
  rw [hc, Complex.ofReal_re]
  congr 1
  field_simp

/-- The exact a⁵ Jacobian/kernel balance for the mixed Coulomb term.
This is the two-density version of the a² potential scaling. -/
theorem coulombPairing_rescale (a : ℝ) (ha : 0 < a) (b : ℝ)
    (ρ σ : ℝ³ → ℝ) :
    coulombPairing (fun x => b ^ 2 * ρ (a⁻¹ • x))
      (fun x => b ^ 2 * σ (a⁻¹ • x)) =
      (b ^ 4 * a ^ 5) * coulombPairing ρ σ := by
  have hs (F : ℝ³ → ℝ) :
      (∫ x, F x) = a ^ 3 * ∫ x, F (a • x) := by
    have h := Measure.integral_comp_smul_of_nonneg
      (volume : Measure ℝ³) F a (hR := ha.le)
    rw [finrank_euclideanSpace_fin] at h
    change (∫ x, F (a • x)) = (a ^ 3)⁻¹ * ∫ x, F x at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'), one_mul]
  have hi (x : ℝ³) :
      (∫ y, ‖a • x - y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • y))) =
        (b ^ 2 * a ^ 2) * ∫ y, ‖x - y‖⁻¹ * σ y := by
    rw [hs (fun y => ‖a • x - y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • y)))]
    have he : (fun y : ℝ³ =>
        ‖a • x - a • y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • (a • y)))) =
        (fun y => (a⁻¹ * b ^ 2) * (‖x - y‖⁻¹ * σ y)) := by
      funext y
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, mul_inv_rev,
        smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      ring
    rw [he, integral_const_mul]
    field_simp [ha.ne']
  unfold coulombPairing
  rw [hs (fun x => b ^ 2 * ρ (a⁻¹ • x) *
    ∫ y, ‖x - y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • y)))]
  have he : (fun x : ℝ³ =>
      b ^ 2 * ρ (a⁻¹ • (a • x)) *
        ∫ y, ‖a • x - y‖⁻¹ * (b ^ 2 * σ (a⁻¹ • y))) =
      (fun x => (b ^ 4 * a ^ 2) * (ρ x * ∫ y, ‖x - y‖⁻¹ * σ y)) := by
    funext x
    rw [hi, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    ring
  rw [he, integral_const_mul]
  ring

/-- The transported direction uses exactly the same pointwise amplitude as Q. -/
theorem unitLinearizedTransport_zeroth_ae (h : RealWeakSpace 1) :
    (RealWeakSpace.toComplex (unitLinearizedTransport h)).val
      (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (unitChoquardAmplitude : ℂ) *
        h.val (MultiIndex.zero 1) (unitChoquardScale⁻¹ • x)) := by
  let a := unitChoquardScale
  let c := unitLinearizedTransportFactor
  let u := h.val (MultiIndex.zero 1)
  have hclass : (RealWeakSpace.toComplex (unitLinearizedTransport h)).val
      (MultiIndex.zero 1) = c • dilation a unitChoquardScale_pos u := by
    have he := (coordinate 1 (MultiIndex.zero 1)).map_smul_of_tower c
      (dilate a unitChoquardScale_pos (RealWeakSpace.toComplex h))
    exact he.trans (congrArg (fun v : L²₃ => c • v)
      (dilate_zeroth a unitChoquardScale_pos (RealWeakSpace.toComplex h)))
  rw [hclass]
  filter_upwards [Lp.coeFn_smul c (dilation a unitChoquardScale_pos u),
    dilation_ae a unitChoquardScale_pos u] with x hc hd
  rw [hc]
  change c • dilation a unitChoquardScale_pos u x = _
  rw [hd]
  change (c : ℂ) * ((dilationAmplitude ℝ³ a : ℂ) * u (a⁻¹ • x)) =
    (unitChoquardAmplitude : ℂ) * u (a⁻¹ • x)
  have hA : dilationAmplitude ℝ³ a ≠ 0 := (Real.rpow_pos_of_pos unitChoquardScale_pos _).ne'
  have hcoef : c * dilationAmplitude ℝ³ a = unitChoquardAmplitude :=
    div_mul_cancel₀ _ hA
  rw [← mul_assoc, ← Complex.ofReal_mul, hcoef]

/-- Exact cross-density covariance, on the L² representatives. -/
theorem unitLinearizedTransport_crossDensity_ae (h : RealWeakSpace 1) :
    crossDensity unitChoquard
      (RealWeakSpace.toComplex (unitLinearizedTransport h)) =ᵐ[volume]
      (fun x => unitChoquardAmplitude ^ 2 *
        crossDensity centeredMinimizer (RealWeakSpace.toComplex h)
          (unitChoquardScale⁻¹ • x)) := by
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure ℝ³)
      (inv_ne_zero unitChoquardScale_pos.ne')).ae centeredRepresentative_ae
  filter_upwards [unitChoquard_zeroth_ae,
    unitLinearizedTransport_zeroth_ae h, hp] with x hQ hh hψ
  unfold crossDensity
  rw [hQ, hh, hψ]
  unfold unitChoquardRepresentative
  let b := unitChoquardAmplitude
  let v := centeredRepresentative (unitChoquardScale⁻¹ • x)
  let w := h.val (MultiIndex.zero 1) (unitChoquardScale⁻¹ • x)
  change (star ((b : ℂ) * v) * ((b : ℂ) * w)).re = b ^ 2 * (star v * w).re
  have he : star ((b : ℂ) * v) * ((b : ℂ) * w) =
      ((b ^ 2 : ℝ) : ℂ) * (star v * w) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma coulombPairing_congr_both_ae {ρ σ ρ' σ' : ℝ³ → ℝ}
    (hρ : ρ =ᵐ[volume] ρ') (hσ : σ =ᵐ[volume] σ') :
    coulombPairing ρ σ = coulombPairing ρ' σ' := by
  unfold coulombPairing
  apply integral_congr_ae
  filter_upwards [hρ] with x hx
  rw [hx]
  congr 1
  apply integral_congr_ae
  exact hσ.mono (fun y hy => congrArg (fun z => ‖x - y‖⁻¹ * z) hy)

/-- The mixed nonlocal term obeys the precise normalization scaling. -/
theorem unitLinearizedTransport_coulomb_pairing (h k : RealWeakSpace 1) :
    coulombPairing
      (crossDensity unitChoquard
        (RealWeakSpace.toComplex (unitLinearizedTransport h)))
      (crossDensity unitChoquard
        (RealWeakSpace.toComplex (unitLinearizedTransport k))) =
      (unitChoquardAmplitude ^ 4 * unitChoquardScale ^ 5) *
        coulombPairing
          (crossDensity centeredMinimizer (RealWeakSpace.toComplex h))
          (crossDensity centeredMinimizer (RealWeakSpace.toComplex k)) := by
  rw [coulombPairing_congr_both_ae (unitLinearizedTransport_crossDensity_ae h)
    (unitLinearizedTransport_crossDensity_ae k)]
  exact coulombPairing_rescale unitChoquardScale unitChoquardScale_pos _ _ _

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma centeredPotential_real_on_real (h : RealWeakSpace 1) :
    ∀ᵐ x ∂volume, (potentialCLM centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy (h.val (MultiIndex.zero 1)) x).im = 0 := by
  rw [potentialCLM_apply]
  filter_upwards [potentialMul_ae centeredMinimizer (h.val (MultiIndex.zero 1)),
    RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1)] with x hp hr
  rw [hp]
  simp only [Complex.mul_im, eulerPotential_im, hr, mul_zero, zero_mul, add_zero]

lemma real_gradient_inner_im (h k : RealWeakSpace 1) :
    (⟪gradientMap (RealWeakSpace.toComplex h),
      gradientMap (RealWeakSpace.toComplex k)⟫_ℂ).im = 0 := by
  rw [PiLp.inner_apply]
  change Complex.imCLM (∑ j : Fin 3,
    ⟪h.val (firstIndex j), k.val (firstIndex j)⟫_ℂ) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  exact L2.inner_im_eq_zero_of_real_ae _ _
    (RealWeakSpace.coordinate_ae_real h (firstIndex j))
    (RealWeakSpace.coordinate_ae_real k (firstIndex j))

/-- The original Hermitian electron form is real on real H¹ tests. -/
theorem electronSesq_real (h k : RealWeakSpace 1) :
    (electronSesq centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy (RealWeakSpace.toComplex h)
        (RealWeakSpace.toComplex k)).im = 0 := by
  have hg := real_gradient_inner_im h k
  have hm := L2.inner_im_eq_zero_of_real_ae (h.val (MultiIndex.zero 1))
    (k.val (MultiIndex.zero 1))
    (RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1))
    (RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1))
  have hp := L2.inner_im_eq_zero_of_real_ae
    (potentialCLM centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy (h.val (MultiIndex.zero 1)))
    (k.val (MultiIndex.zero 1)) (centeredPotential_real_on_real h)
    (RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1))
  change (⟪(RealWeakSpace.toComplex h).val (MultiIndex.zero 1),
    (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).im = 0 at hm
  change (⟪potentialCLM centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy
      ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1)),
    (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).im = 0 at hp
  unfold electronSesq
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, hg, hm, hp, mul_zero, sub_zero]

private lemma electron_add_right (h k l : WeakSpace 1) :
    electronSesq centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy h (k+l) =
      electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy h k +
      electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy h l := by
  rw [← electronSesq_conj_symm, electronSesq_add_left, star_add,
    electronSesq_conj_symm, electronSesq_conj_symm]

private lemma electron_smul_right (h k : WeakSpace 1) (c : ℂ) :
    electronSesq centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy h (c • k) =
      c * electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy h k := by
  rw [← electronSesq_conj_symm, electronSesq_smul_left, star_mul, star_star,
    electronSesq_conj_symm]
  exact mul_comm
    (electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy h k) c

/-- The electron quadratic splits exactly, not merely by a norm bound. -/
theorem electronForm_real_imag_split (h k : RealWeakSpace 1) :
    electronForm centeredMinimizer
      (RealWeakSpace.toComplex h + Complex.I • RealWeakSpace.toComplex k) =
      electronForm centeredMinimizer (RealWeakSpace.toComplex h) +
      electronForm centeredMinimizer (RealWeakSpace.toComplex k) := by
  let B := electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
  let u := RealWeakSpace.toComplex h
  let v := RealWeakSpace.toComplex k
  have hi := electronSesq_real h k
  change (B u v).im = 0 at hi
  have hs : B v u = B u v := by
    have hc := electronSesq_conj_symm centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy v u
    have hstar : star (B u v) = B u v := by
      apply Complex.ext <;>
        simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hi, neg_zero]
    exact hc.symm.trans hstar
  have he : B (u + Complex.I • v) (u + Complex.I • v) = B u u + B v v := by
    dsimp only [B]
    rw [electronSesq_add_left, electron_add_right, electron_add_right,
      electron_smul_right, electronSesq_smul_left, electronSesq_smul_left,
      electron_smul_right]
    change B u u + Complex.I * B u v +
      ((star Complex.I) * B v u + (star Complex.I) * (Complex.I * B v v)) = _
    rw [hs]
    norm_num only [Complex.star_def, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    dsimp only [B]
    ring
  have hr := congrArg Complex.re he
  simp only [Complex.add_re] at hr
  change electronForm centeredMinimizer (u + Complex.I • v) =
    electronForm centeredMinimizer u + electronForm centeredMinimizer v
  rw [← electronSesq_re_self centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy (u + Complex.I • v),
    ← electronSesq_re_self centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy u,
    ← electronSesq_re_self centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy v]
  exact hr

local instance pekarElectronRealImaginaryFormsFact : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  have he : ENNReal.ofReal (6/5 : ℝ) = (6/5 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6/5 by norm_num)⟩

/-- The source real cross field ignores the imaginary tangent exactly. -/
theorem crossDensityField_real_imag (h k : RealWeakSpace 1) :
    crossDensityField centeredMinimizer
      (RealWeakSpace.toComplex h + Complex.I • RealWeakSpace.toComplex k) =
      crossDensityField centeredMinimizer (RealWeakSpace.toComplex h) := by
  let u := RealWeakSpace.toComplex h
  let v := RealWeakSpace.toComplex k
  let z := u + Complex.I • v
  have hz : z.val (MultiIndex.zero 1) = u.val (MultiIndex.zero 1) +
      Complex.I • v.val (MultiIndex.zero 1) := by
    have ha := (coordinate 1 (MultiIndex.zero 1)).map_add u (Complex.I • v)
    have hs := (coordinate 1 (MultiIndex.zero 1)).map_smul Complex.I v
    exact ha.trans (congrArg (fun w : L²₃ => u.val (MultiIndex.zero 1) + w) hs)
  have hd : crossDensity centeredMinimizer z =ᵐ[volume]
      crossDensity centeredMinimizer u := by
    filter_upwards [RealWeakSpace.coordinate_ae_real centeredRealMinimizer
        (MultiIndex.zero 1),
      RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1),
      Lp.coeFn_add (u.val (MultiIndex.zero 1)) (Complex.I • v.val (MultiIndex.zero 1)),
      Lp.coeFn_smul Complex.I (v.val (MultiIndex.zero 1))] with x hψ hk ha hs
    change (centeredMinimizer.val (MultiIndex.zero 1) x).im = 0 at hψ
    change (v.val (MultiIndex.zero 1) x).im = 0 at hk
    unfold crossDensity
    rw [hz, ha]
    simp only [Pi.add_apply]
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.star_def, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, hψ, hk, zero_mul, mul_zero, one_mul,
      sub_zero, add_zero, zero_add, neg_zero]
  let hA := (crossDensity_memLp_sixFifths centeredMinimizer z).ofReal (K := ℂ)
  let hB := (crossDensity_memLp_sixFifths centeredMinimizer u).ofReal (K := ℂ)
  have he : hA.toLp (fun x => (crossDensity centeredMinimizer z x : ℂ)) =
      hB.toLp (fun x => (crossDensity centeredMinimizer u x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp, hd] with x ha hb hx
    with_unfolding_all exact
      (ha.trans ((congrArg (fun r : ℝ => (r : ℂ)) hx).trans hb.symm))
  change dualSobolevOperator
      (hA.toLp (fun x => (crossDensity centeredMinimizer z x : ℂ))) =
    dualSobolevOperator
      (hB.toLp (fun x => (crossDensity centeredMinimizer u x : ℂ)))
  exact congrArg dualSobolevOperator he

/-- The exact real/imaginary Hessian decomposition Q(h+ik)=ℓ[h]+a[k]. -/
theorem quarticQ_real_imag_split (h k : RealWeakSpace 1) :
    quadraticForm (RealWeakSpace.toComplex h + Complex.I • RealWeakSpace.toComplex k) =
      physicalLinearizedRealForm h h +
        electronForm centeredMinimizer (RealWeakSpace.toComplex k) := by
  rw [physicalLinearizedRealForm_self]
  unfold quadraticForm quarticLinearField
  rw [electronForm_real_imag_split, crossDensityField_real_imag]
  ring

end StrongCoupling.Pekar

end
