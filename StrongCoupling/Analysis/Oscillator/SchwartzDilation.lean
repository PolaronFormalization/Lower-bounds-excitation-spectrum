module

public import MathPhys.Analysis.Measure.Dilation
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Normalized dilations on the real line
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory MathPhys.L2
noncomputable section

namespace StrongCoupling.Oscillator

lemma dilation_symm_apply (a : ℝ) (ha : 0 < a) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (dilation a ha).symm u = dilation a⁻¹ (inv_pos.mpr ha) u := by
  apply (dilation a ha).injective
  exact ((dilation a ha).apply_symm_apply u).trans (dilationMap_inverse a ha u).symm

lemma dilation_symm_ae (a : ℝ) (ha : 0 < a) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (dilation a ha).symm u =ᵐ[volume]
      (fun x => (dilationAmplitude ℝ a⁻¹ : ℂ) • u (a * x)) := by
  rw [dilation_symm_apply]
  simpa only [inv_inv, smul_eq_mul] using dilation_ae a⁻¹ (inv_pos.mpr ha) u

def spatialScale (a : ℝ) (ha : a ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 a ha)

lemma spatialScale_apply (a : ℝ) (ha : a ≠ 0) (p : ℝ) : spatialScale a ha p = a • p := rfl

def schwartzDilation (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  (dilationAmplitude ℝ a : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spatialScale a⁻¹ (inv_ne_zero (ne_of_gt ha)))) f

lemma schwartzDilation_apply (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) (p : ℝ) :
    schwartzDilation a ha f p = (dilationAmplitude ℝ a : ℂ) • f (a⁻¹ • p) := rfl

lemma dilation_schwartz (a : ℝ) (ha : 0 < a) (f : SchwartzMap ℝ ℂ) :
    MathPhys.L2.dilation (V := ℝ) (H := ℂ) a ha (f.toLp 2) = (schwartzDilation a ha f).toLp 2 := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero (ne_of_gt ha))
  filter_upwards [dilationMap_ae a ha (f.toLp 2),hq.ae (f.coeFn_toLp 2 (volume : Measure ℝ)),
    (schwartzDilation a ha f).coeFn_toLp 2 (volume : Measure ℝ)] with p hd hf hs
  change dilationMap a ha (f.toLp 2) p = _
  rw [hd,hs]
  change (dilationAmplitude ℝ a : ℂ) • (f.toLp 2 (volume : Measure ℝ)) (a⁻¹ • p) = _
  rw [hf]
  rfl

end StrongCoupling.Oscillator
