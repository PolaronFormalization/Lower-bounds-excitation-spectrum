module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier transform and reciprocal dilation

The identity is proved on Hilbert-valued Schwartz functions by changing
variables in the physical Fourier integral and then extended by density.
-/

@[expose] public section

noncomputable section

open MeasureTheory MathPhys.L2
open scoped InnerProductSpace

namespace StrongCoupling

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (a : ℝ) (ha : 0 < a)

include ha
theorem dilationAmplitude_mul_jacobian (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    dilationAmplitude V a * a ^ Module.finrank ℝ V = dilationAmplitude V a⁻¹ := by
  unfold dilationAmplitude
  rw [← Real.rpow_natCast, ← Real.rpow_add ha, ← Real.rpow_neg_eq_inv_rpow]
  congr 1
  ring

omit [CompleteSpace H] in
theorem fourierIntegral_dilation (f : V → H) (p : V) :
    fourierIntegral (fun x => (dilationAmplitude V a : ℂ) • f (a⁻¹ • x)) p =
      (dilationAmplitude V a⁻¹ : ℂ) • fourierIntegral f (a • p) := by
  have hphase (x : V) : fourierPhase p x = fourierPhase (a • p) (a⁻¹ • x) := by
    rw [fourierPhase, fourierPhase, real_inner_smul_left, real_inner_smul_right,
      inv_mul_cancel_left₀ ha.ne']
  have he (x : V) :
      fourierPhase p x • (dilationAmplitude V a : ℂ) • f (a⁻¹ • x) =
        (dilationAmplitude V a : ℂ) •
          (fourierPhase (a • p) (a⁻¹ • x) • f (a⁻¹ • x)) := by
    rw [hphase x, smul_comm]
  unfold fourierIntegral
  simp_rw [he]
  rw [MeasureTheory.integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => fourierPhase (a • p) x • f x) ha.le,
    ← Complex.coe_smul, smul_smul (dilationAmplitude V a : ℂ), ← Complex.ofReal_mul,
    dilationAmplitude_mul_jacobian a ha, smul_comm]

/-- Physical Fourier transform exchanges a length dilation with its reciprocal. -/
theorem physicalFourier_dilation (u : Lp H 2 (volume : Measure V)) :
    physicalFourier V H (dilation a ha u) =
      dilation a⁻¹ (inv_pos.mpr ha) (physicalFourier V H u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := V) (F := H) (p := 2)
    (μ := (volume : Measure V)) (by norm_num)
  refine hd.induction_on u (isClosed_eq
    ((physicalFourier V H).continuous.comp (dilation a ha).continuous)
    ((dilation a⁻¹ (inv_pos.mpr ha)).continuous.comp (physicalFourier V H).continuous)) ?_
  intro f
  let e : V ≃L[ℝ] V :=
    { toFun := fun x => a⁻¹ • x
      invFun := fun x => a • x
      left_inv := smul_inv_smul₀ ha.ne'
      right_inv := inv_smul_smul₀ ha.ne'
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c x => smul_comm _ c x
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let g := (dilationAmplitude V a : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have hg : dilation a ha (f.toLp 2 (volume : Measure V)) = g.toLp 2 volume := by
    apply Lp.ext
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure V) (inv_ne_zero ha.ne')
    filter_upwards [dilation_ae a ha (f.toLp 2 (volume : Measure V)), g.coeFn_toLp 2 volume,
      hq.ae (f.coeFn_toLp 2 volume)] with x hx h₁ h₂
    rw [hx, h₁, h₂]
    rfl
  change physicalFourier V H (dilation a ha (f.toLp 2 volume)) =
    dilation a⁻¹ (inv_pos.mpr ha) (physicalFourier V H (f.toLp 2 volume))
  rw [hg]
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure V) ha.ne'
  filter_upwards [physicalFourier_schwartz_ae g, dilation_ae a⁻¹ (inv_pos.mpr ha)
    (physicalFourier V H (f.toLp 2 volume)), hq.ae (physicalFourier_schwartz_ae f)]
    with p hp h₁ h₂
  rw [hp, h₁, inv_inv, h₂]
  exact fourierIntegral_dilation a ha (f : V → H) p

end StrongCoupling
