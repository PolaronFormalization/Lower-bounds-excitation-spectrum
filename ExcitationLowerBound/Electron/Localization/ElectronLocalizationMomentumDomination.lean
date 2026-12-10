import ExcitationLowerBound.Electron.Localization.ElectronLocalizationDerivatives
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.MomentumCommutators
import StrongCoupling.Spatial.Fock.Sectors
import StrongCoupling.Spatial.Fock.SmoothProductCore
import StrongCoupling.Spatial.Fock.WeylDerivative

/-!
# Electron Localization Momentum Domination
-/

section

/-! Exact Fock-valued kinetic center integral, before the outer electron
integration. All scalar integrability and cancellation are derived. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma electronLocalizationCoefficient_sq_integrable (L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => electronLocalizationCoefficient L y x ^ 2) volume := by
  let e : Spatial.EuclideanSpace3 ≃ₜ Spatial.EuclideanSpace3 :=
    (Homeomorph.subLeft x).trans (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL.ne'))
  have hs : HasCompactSupport (fun z => electronLocalizationProfile z ^ 2) :=
    electronLocalizationProfile_hasCompactSupport.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)
  have ht : Integrable (fun y => electronLocalizationProfile (L⁻¹ • (x-y)) ^ 2) volume := by
    exact ((electronLocalizationProfile_contDiff.continuous.pow 2).comp e.continuous).integrable_of_hasCompactSupport
      (hs.comp_homeomorph e)
  simpa only [electronLocalizationCoefficient, mul_pow] using ht.const_mul (dilationAmplitude L ^ 2)

private def localizationDerivativeSquare (L : ℝ) (j : Fin 3)
    (x : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 → ℝ :=
  fun y => electronLocalizationCoefficientDerivative L j y x ^ (2 : ℕ)

lemma electronLocalizationCoefficientDerivative_sq_integrable (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    Integrable (localizationDerivativeSquare L j x)
      (volume : Measure Spatial.EuclideanSpace3) := by
  let e : Spatial.EuclideanSpace3 ≃ₜ Spatial.EuclideanSpace3 :=
    (Homeomorph.subLeft x).trans (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL.ne'))
  have hd : Continuous (fun y : Spatial.EuclideanSpace3 => electronLocalizationCoefficientDerivative L j y x) := by
    exact continuous_const.mul ((electronLocalizationProfileDerivative_continuous j).comp e.continuous)
  have hs : HasCompactSupport (fun y : Spatial.EuclideanSpace3 => electronLocalizationCoefficientDerivative L j y x) := by
    exact ((electronLocalizationProfileDerivative_hasCompactSupport j).comp_homeomorph e).comp_left
      (g := fun r : ℝ => (dilationAmplitude L * L⁻¹) * r) (by ring)
  have hs₂ : HasCompactSupport (fun y : Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficientDerivative L j y x ^ (2 : ℕ)) :=
    hs.comp_left (g := fun r : ℝ => r ^ (2 : ℕ)) (by norm_num)
  exact (hd.pow 2).integrable_of_hasCompactSupport hs₂

lemma electronLocalizationCoefficient_cross_integrable (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => electronLocalizationCoefficient L y x *
      electronLocalizationCoefficientDerivative L j y x) volume := by
  have hp : Integrable (fun z => electronLocalizationProfile z * electronLocalizationProfileDerivative j z) volume :=
    (electronLocalizationProfile_contDiff.continuous.mul
      (electronLocalizationProfileDerivative_continuous j)).integrable_of_hasCompactSupport
        electronLocalizationProfile_hasCompactSupport.mul_right
  let e : Spatial.EuclideanSpace3 ≃ₜ Spatial.EuclideanSpace3 :=
    (Homeomorph.subLeft x).trans (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL.ne'))
  have hs : HasCompactSupport (fun z => electronLocalizationProfile z * electronLocalizationProfileDerivative j z) :=
    electronLocalizationProfile_hasCompactSupport.mul_right
  have ht₀ : Integrable (fun y => electronLocalizationProfile (L⁻¹ • (x-y)) *
      electronLocalizationProfileDerivative j (L⁻¹ • (x-y))) volume := by
    exact ((electronLocalizationProfile_contDiff.continuous.mul
      (electronLocalizationProfileDerivative_continuous j)).comp e.continuous).integrable_of_hasCompactSupport
      (hs.comp_homeomorph e)
  have ht := ht₀.const_mul (dilationAmplitude L ^ 2 * L⁻¹)
  convert ht using 1
  funext y
  dsimp only [electronLocalizationCoefficient, electronLocalizationCoefficientDerivative]
  ring

private lemma localization_fock_norm_expansion (c d : ℝ) (u v : Spatial.Bosons.BosonicFockSpace) :
    ‖c • v + d • u‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 +
      (c * d) * (2 * (⟪v, u⟫_ℂ).re) + d ^ 2 * ‖u‖ ^ 2 := by
  have hx : (⟪c • v, d • u⟫_ℂ).re = c * d * (⟪v,u⟫_ℂ).re := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rw [inner_smul_left, inner_smul_right]
    change (star (c : ℂ) * ((d : ℂ) * ⟪v, u⟫_ℂ)).re = c * d * (⟪v,u⟫_ℂ).re
    have hc : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    rw [hc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hn := norm_add_sq (𝕜 := ℂ) (c • v) (d • u)
  change ‖c • v + d • u‖ ^ 2 = ‖c • v‖ ^ 2 +
    2 * (⟪c • v, d • u⟫_ℂ).re + ‖d • u‖ ^ 2 at hn
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, hx] at hn
  rw [hn]
  ring

/-- The exact kinetic center identity in the original bosonic Fock fiber.
Taking u=Ψ(x), v=∂jΨ(x) gives the integrand of the source IMS formula. -/
theorem electronLocalization_kinetic_center_identity (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) :
    Integrable (fun y => ‖electronLocalizationCoefficient L y x • v +
      electronLocalizationCoefficientDerivative L j y x • u‖ ^ 2) volume ∧
    (∫ y, ‖electronLocalizationCoefficient L y x • v +
      electronLocalizationCoefficientDerivative L j y x • u‖ ^ 2 ∂volume) =
      ‖v‖ ^ 2 + (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u‖ ^ 2 := by
  have h₁ := (electronLocalizationCoefficient_sq_integrable L hL x).mul_const (‖v‖ ^ 2)
  have h₂ := (electronLocalizationCoefficient_cross_integrable L hL j x).mul_const (2 * (⟪v, u⟫_ℂ).re)
  have h₃ := (electronLocalizationCoefficientDerivative_sq_integrable L hL j x).mul_const (‖u‖ ^ 2)
  have he : (fun y => ‖electronLocalizationCoefficient L y x • v +
      electronLocalizationCoefficientDerivative L j y x • u‖ ^ 2) =
      fun y => (electronLocalizationCoefficient L y x ^ 2 * ‖v‖ ^ 2 +
        (electronLocalizationCoefficient L y x * electronLocalizationCoefficientDerivative L j y x) *
          (2 * (⟪v, u⟫_ℂ).re)) + electronLocalizationCoefficientDerivative L j y x ^ 2 * ‖u‖ ^ 2 := by
    funext y
    exact localization_fock_norm_expansion _ _ u v
  rw [he]
  refine ⟨(h₁.add h₂).add h₃, ?_⟩
  have hsplit := integral_add (h₁.add h₂) h₃
  have hsplit₂ := integral_add h₁ h₂
  simp only [Pi.add_apply, localizationDerivativeSquare] at hsplit hsplit₂
  rw [hsplit, hsplit₂, integral_mul_const, integral_mul_const, integral_mul_const,
    electronLocalizationCoefficient_integral_sq L hL x,
    electronLocalizationCoefficient_derivative_cancellation L hL j x,
    electronLocalizationCoefficientDerivative_integral_sq L hL j x]
  ring

end Spatial.Analysis

end
end

section

/-! Literal localized compact C¹ Fock-valued functions, their actual original
L² classes, and momentum-graph derivatives. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

lemma electronLocalizationCoefficient_contDiff (L : ℝ) (y : Spatial.EuclideanSpace3) :
    ContDiff ℝ ∞ (electronLocalizationCoefficient L y) := by
  unfold electronLocalizationCoefficient
  have harg : ContDiff ℝ ∞ (fun x : Spatial.EuclideanSpace3 => L⁻¹ • (x - y)) := by fun_prop
  exact contDiff_const.mul (electronLocalizationProfile_contDiff.comp harg)

/-- The literal pointwise localized compact-core function. -/
def electronLocalizationCoreValue (L : ℝ) (y : Spatial.EuclideanSpace3)
    (f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (x : Spatial.EuclideanSpace3) : Spatial.Bosons.BosonicFockSpace :=
  electronLocalizationCoefficient L y x • f x

lemma electronLocalizationCoreValue_contDiff (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (electronLocalizationCoreValue L y f) := by
  have hc : ContDiff ℝ 1 (electronLocalizationCoefficient L y) :=
    (electronLocalizationCoefficient_contDiff L y).of_le (by simp)
  exact hc.smul hf

lemma electronLocalizationCoreValue_hasCompactSupport (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hs : HasCompactSupport f) :
    HasCompactSupport (electronLocalizationCoreValue L y f) := by
  apply hs.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  have hf₀ : f x = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hx
  change electronLocalizationCoefficient L y x • f x = 0
  rw [hf₀, smul_zero]

/-- The genuine product derivative, with the scalar derivative already verified. -/
lemma electronLocalizationCoreValue_fderiv (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace} (hf : ContDiff ℝ 1 f)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (electronLocalizationCoreValue L y f) x (momentumAxis j) =
      electronLocalizationCoefficient L y x • fderiv ℝ f x (momentumAxis j) +
        electronLocalizationCoefficientDerivative L j y x • f x := by
  have hc : DifferentiableAt ℝ (electronLocalizationCoefficient L y) x :=
    (electronLocalizationCoefficient_contDiff L y).differentiable (by simp) x
  have hd := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] Spatial.Bosons.BosonicFockSpace =>
    T (momentumAxis j)) (fderiv_fun_smul hc (hf.differentiable (by norm_num) x))
  change (fderiv ℝ (fun z : Spatial.EuclideanSpace3 => electronLocalizationCoefficient L y z • f z) x)
    (momentumAxis j) = _
  simpa only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, electronLocalizationCoefficient_fderiv] using hd

/-- The existing localization CLM agrees with the actual compact-core L² class. -/
lemma electronLocalization_compactCore_eq (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    electronLocalization L y (compactFunctionL2 f hf.continuous hs) =
      compactFunctionL2 (electronLocalizationCoreValue L y f)
        (electronLocalizationCoreValue_contDiff L y hf).continuous
        (electronLocalizationCoreValue_hasCompactSupport L y hs) := by
  apply Lp.ext
  filter_upwards [electronLocalization_ae L y (compactFunctionL2 f hf.continuous hs),
    compactFunctionL2_ae f hf.continuous hs,
    compactFunctionL2_ae (electronLocalizationCoreValue L y f)
      (electronLocalizationCoreValue_contDiff L y hf).continuous
      (electronLocalizationCoreValue_hasCompactSupport L y hs)] with x hl hf₀ hg₀
  rw [hl, hg₀, hf₀]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ)
    (electronLocalizationCoefficient L y x) (f x)).symm

/-- All original momentum-coordinate graph derivatives of the localized compact
core are obtained from the actual product rule, not postulated. -/
theorem electronLocalization_compactCore_momentum_graph (L : ℝ) (y : Spatial.EuclideanSpace3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (j : Fin 3) :
    ∃ d : Spatial.Bosons.ElectronPhononSpace,
      d =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] (fun x =>
        electronLocalizationCoefficient L y x • fderiv ℝ f x (momentumAxis j) +
          electronLocalizationCoefficientDerivative L j y x • f x) ∧
      (electronLocalization L y (compactFunctionL2 f hf.continuous hs), (-Complex.I) • d) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
  let g := electronLocalizationCoreValue L y f
  have hg : ContDiff ℝ 1 g := electronLocalizationCoreValue_contDiff L y hf
  have hgs : HasCompactSupport g := electronLocalizationCoreValue_hasCompactSupport L y hs
  have hd := smoothTestAxisDerivative_continuous g j hg
  have hpartial := smoothTest_hasStrongPartial g j hg
  let d := compactFunctionL2 (smoothTestAxisDerivative g j) hd (strongPartial_hasCompactSupport hgs hpartial)
  refine ⟨d, ?_, ?_⟩
  · filter_upwards [compactFunctionL2_ae (smoothTestAxisDerivative g j) hd
      (strongPartial_hasCompactSupport hgs hpartial)] with x hx
    exact hx.trans (electronLocalizationCoreValue_fderiv L y hf j x)
  · rw [electronLocalization_compactCore_eq L y hf hs]
    exact Spatial.Bosons.weylDerivative_compact_momentum_graph hg.continuous hgs hpartial hd

end Spatial.Analysis

end
end

section

/-! The outer Fubini step for the original Fock-valued compact-core kinetic IMS. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private lemma compactFock_norm_sq
    (u : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (hu : Continuous u) (hs : HasCompactSupport u) :
    ‖compactFunctionL2 u hu hs‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂volume := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [compactFunctionL2_ae u hu hs] with x hx
  rw [hx]

private def electronLocalizationKineticJoint (L : ℝ) (j : Fin 3)
    (f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℝ :=
  ‖electronLocalizationCoefficient L p.1 p.2 • fderiv ℝ f p.2 (momentumAxis j) +
    electronLocalizationCoefficientDerivative L j p.1 p.2 • f p.2‖ ^ 2

private lemma electronLocalizationKineticJoint_integrable (L : ℝ) (hL : 0 < L)
    (j : Fin 3) {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (electronLocalizationKineticJoint L j f)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hdf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hds : HasCompactSupport (fun x => fderiv ℝ f x (momentumAxis j)) :=
    hs.fderiv_apply ℝ (momentumAxis j)
  have hdi : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2) volume :=
    (hdf.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2)
      exact hds.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  have hfi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖f x‖ ^ 2)
      exact hs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  have hR : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 + C * ‖f x‖ ^ 2) volume :=
    hdi.add (hfi.const_mul C)
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficient L p.1 p.2) := electronLocalizationCoefficient_continuous L
  have hd : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficientDerivative L j p.1 p.2) := by
    unfold electronLocalizationCoefficientDerivative
    have harg : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        L⁻¹ • (p.2 - p.1)) := by fun_prop
    exact continuous_const.mul ((electronLocalizationProfileDerivative_continuous j).comp harg)
  have hm : Measurable (electronLocalizationKineticJoint L j f) := by
    unfold electronLocalizationKineticJoint
    exact (((hc.smul (hdf.comp continuous_snd)).add
      (hd.smul (hf.continuous.comp continuous_snd))).norm.pow 2).measurable
  have hn (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
      0 ≤ electronLocalizationKineticJoint L j f p := sq_nonneg _
  have hi (x : Spatial.EuclideanSpace3) :
      (∫⁻ y, ENNReal.ofReal (electronLocalizationKineticJoint L j f (y, x)) ∂volume) =
        ENNReal.ofReal (‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 + C * ‖f x‖ ^ 2) := by
    obtain ⟨hint, heq⟩ := electronLocalization_kinetic_center_identity L hL j x
      (f x) (fderiv ℝ f x (momentumAxis j))
    change (∫⁻ y, ENNReal.ofReal (‖electronLocalizationCoefficient L y x •
      fderiv ℝ f x (momentumAxis j) + electronLocalizationCoefficientDerivative L j y x • f x‖ ^ 2) ∂volume) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun _ => sq_nonneg _)), heq]
  refine ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr ?_⟩
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [hi]
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun z => sq_nonneg _))
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x =>
    add_nonneg (sq_nonneg _) (mul_nonneg hC (sq_nonneg _))))).mp hR.hasFiniteIntegral

/-- Exact outer integrated kinetic IMS for a literal compact C¹ Fock-valued core.
The left side is the squared L² norm of the true localized derivative. -/
theorem electronLocalization_compactCore_kinetic_IMS (L : ℝ) (hL : 0 < L)
    (j : Fin 3) {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (∫ y : Spatial.EuclideanSpace3,
      ‖compactFunctionL2 (smoothTestAxisDerivative (electronLocalizationCoreValue L y f) j)
        (smoothTestAxisDerivative_continuous _ j (electronLocalizationCoreValue_contDiff L y hf))
        (strongPartial_hasCompactSupport
          (electronLocalizationCoreValue_hasCompactSupport L y hs)
          (smoothTest_hasStrongPartial _ j (electronLocalizationCoreValue_contDiff L y hf)))‖ ^ 2 ∂volume) =
      ‖compactFunctionL2 (smoothTestAxisDerivative f j)
        (smoothTestAxisDerivative_continuous f j hf)
        (strongPartial_hasCompactSupport hs (smoothTest_hasStrongPartial f j hf))‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) *
        ‖compactFunctionL2 f hf.continuous hs‖ ^ 2 := by
  have hJ := electronLocalizationKineticJoint_integrable L hL j hf hs
  have hJ' : Integrable (Function.uncurry (fun y x =>
      electronLocalizationKineticJoint L j f (y,x)))
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := hJ
  have hswap := integral_integral_swap hJ'
  have hleft (y : Spatial.EuclideanSpace3) :
      ‖compactFunctionL2 (smoothTestAxisDerivative (electronLocalizationCoreValue L y f) j)
        (smoothTestAxisDerivative_continuous _ j (electronLocalizationCoreValue_contDiff L y hf))
        (strongPartial_hasCompactSupport
          (electronLocalizationCoreValue_hasCompactSupport L y hs)
          (smoothTest_hasStrongPartial _ j (electronLocalizationCoreValue_contDiff L y hf)))‖ ^ 2 =
        ∫ x, electronLocalizationKineticJoint L j f (y,x) ∂volume := by
    rw [compactFock_norm_sq]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => congrArg (fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2)
      (electronLocalizationCoreValue_fderiv L y hf j x))
  simp_rw [hleft]
  rw [hswap]
  have hcenter (x : Spatial.EuclideanSpace3) :=
    (electronLocalization_kinetic_center_identity L hL j x
      (f x) (fderiv ℝ f x (momentumAxis j))).2
  simp_rw [show ∀ x, (∫ y, electronLocalizationKineticJoint L j f (y,x) ∂volume) =
      ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖f x‖ ^ 2
      from fun x => hcenter x]
  have hD : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDs : HasCompactSupport (fun x => fderiv ℝ f x (momentumAxis j)) :=
    hs.fderiv_apply ℝ (momentumAxis j)
  have hDi : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2) volume :=
    (hD.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2)
      exact hDs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  have hfi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖f x‖ ^ 2)
      exact hs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  rw [integral_add hDi (hfi.const_mul _), integral_const_mul]
  have hnormD := compactFock_norm_sq (smoothTestAxisDerivative f j)
    (smoothTestAxisDerivative_continuous f j hf)
    (strongPartial_hasCompactSupport hs (smoothTest_hasStrongPartial f j hf))
  have hnormF := compactFock_norm_sq f hf.continuous hs
  rw [hnormD, hnormF]
  rfl

end Spatial.Analysis

end
end

section

/-! The coordinate momentum is dominated by the actual radial momentum on
original electron–phonon space. -/
noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original coordinate momentum is defined on every finite-energy form
vector and bounded by its radial momentum action. -/
theorem electronLocalization_form_momentum_domination (j : Fin 3)
    (u : FreeFormDomain) :
    ∃ hj : (u.val : ElectronPhononSpace) ∈
      (momentumOperator (H := BosonicFockSpace) j).domain,
      ‖momentumOperator (H := BosonicFockSpace) j ⟨(u.val : ElectronPhononSpace), hj⟩‖ ≤
        ‖freeMomentumModulus
          ⟨(u.val : ElectronPhononSpace), freeForm_momentum_mem
            (show freeFormOperator.domain from u)⟩‖ := by
  let v : freeFormOperator.domain := u
  obtain ⟨hj, hbound⟩ := physicalSectorMultiplier_domination
    (fun (_ : ℕ) (q : Spatial.EuclideanSpace3) => q j)
    (fun (_ : ℕ) (q : Spatial.EuclideanSpace3) => ‖q‖)
    (fun _ => electronCoordinate_measurable j) (C := 1) (by norm_num)
    (fun _ q => by simpa only [one_mul, abs_norm] using electronCoordinate_abs_le q j)
    ⟨(u.val : ElectronPhononSpace), freeForm_momentum_mem v⟩
  have hbound' :
      ‖electronMomentumCoordinate j ⟨u.val, hj⟩‖ ≤
        ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem
          (show freeFormOperator.domain from u)⟩‖ := by
    simpa only [electronMomentumCoordinate, freeMomentumModulus, v, one_mul] using hbound
  have hg : (u.val, electronMomentumCoordinate j ⟨u.val, hj⟩) ∈
      (momentumOperator (H := BosonicFockSpace) j).graph :=
    (commutatorMomentum_graph j _ _).mp ((electronMomentumCoordinate j).mem_graph ⟨u.val, hj⟩)
  have hm := (momentumOperator (H := BosonicFockSpace) j).mem_domain_of_mem_graph hg
  refine ⟨hm, ?_⟩
  have heq := (momentumOperator (H := BosonicFockSpace) j).mem_graph_snd_inj
    ((momentumOperator (H := BosonicFockSpace) j).mem_graph ⟨u.val, hm⟩) hg rfl
  calc
    ‖momentumOperator (H := BosonicFockSpace) j ⟨u.val, hm⟩‖ =
        ‖electronMomentumCoordinate j ⟨u.val, hj⟩‖ := congrArg norm heq
    _ ≤ _ := hbound'

end Spatial.Analysis

end
end
