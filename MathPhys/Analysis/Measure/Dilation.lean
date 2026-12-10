module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Unitary dilations on L²

In a finite-dimensional real inner-product space of dimension `d`, the
dilation by `a > 0` acts as `a^(-d/2) f(p/a)`. The Jacobian identity proves
that this action is unitary for Hilbert-valued L² functions. All formulas
are identities of equivalence classes or almost-everywhere representatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace MathPhys.L2

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Change of variables under nonzero scalar dilation. -/
theorem integral_smul (a : ℝ) (ha : a ≠ 0) (f : V → ℝ) (hf : StronglyMeasurable f) :
    (∫ x, f (a • x)) = |(a ^ Module.finrank ℝ V)⁻¹| * ∫ x, f x := by
  have hm := Measure.map_addHaar_smul (volume : Measure V) ha
  calc
    _ = ∫ x, f x ∂Measure.map (fun x : V => a • x) volume :=
      (integral_map (measurable_const_smul a).aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
      rfl

/-- The amplitude compensating for the Jacobian of dilation. -/
def dilationAmplitude (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (a : ℝ) : ℝ := a ^ (-(Module.finrank ℝ V : ℝ) / 2)

omit [MeasurableSpace V] [BorelSpace V] in
theorem dilationAmplitude_sq (a : ℝ) (ha : 0 < a) :
    dilationAmplitude V a ^ 2 * a ^ Module.finrank ℝ V = 1 := by
  unfold dilationAmplitude
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  norm_num only [Nat.cast_ofNat]
  rw [show -(Module.finrank ℝ V : ℝ) / 2 * (2 : ℝ) = -(Module.finrank ℝ V : ℝ) by ring]
  rw [Real.rpow_neg ha.le, Real.rpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero _ ha.ne')

/-- The normalized scaled representative of an L² vector. -/
def dilationRepresentative (a : ℝ) (u : Lp H 2 (volume : Measure V)) : V → H :=
  fun p => (dilationAmplitude V a : ℂ) • u (a⁻¹ • p)

theorem dilationRepresentative_measurable (a : ℝ) (u : Lp H 2 (volume : Measure V)) :
    StronglyMeasurable (dilationRepresentative a u) :=
  ((Lp.stronglyMeasurable u).comp_measurable (measurable_const_smul a⁻¹)).const_smul _

theorem dilationRepresentative_memLp (a : ℝ) (ha : 0 < a)
    (u : Lp H 2 (volume : Measure V)) : MemLp (dilationRepresentative a u) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (dilationRepresentative_measurable a u).aestronglyMeasurable).mpr
  have hv := (Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)
  have hm := Measure.map_addHaar_smul (volume : Measure V) (inv_ne_zero ha.ne')
  have hvmap : Integrable (fun p : V => ‖u p‖ ^ 2)
      (Measure.map (fun p : V => a⁻¹ • p) volume) := by
    rw [hm]
    exact hv.smul_measure ENNReal.ofReal_ne_top
  have h := (hvmap.comp_aemeasurable (measurable_const_smul a⁻¹).aemeasurable).const_mul
    (dilationAmplitude V a ^ 2)
  simpa only [dilationRepresentative, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_comm (dilationAmplitude V a ^ 2), Function.comp_def] using h

theorem dilationRepresentative_integral_sq (a : ℝ) (ha : 0 < a)
    (u : Lp H 2 (volume : Measure V)) :
    (∫ p, ‖dilationRepresentative a u p‖ ^ 2) = ∫ p, ‖u p‖ ^ 2 := by
  simp only [dilationRepresentative, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, integral_smul a⁻¹ (inv_ne_zero ha.ne')
    (fun p => ‖u p‖ ^ 2) ((Lp.stronglyMeasurable u).norm.pow 2)]
  rw [← inv_pow, inv_inv, abs_of_nonneg (pow_nonneg ha.le _), ← mul_assoc,
    dilationAmplitude_sq a ha, one_mul]

/-- Dilation of an L² equivalence class. -/
def dilationMap (a : ℝ) (ha : 0 < a) (u : Lp H 2 (volume : Measure V)) :
    Lp H 2 (volume : Measure V) := (dilationRepresentative_memLp a ha u).toLp _

theorem dilationMap_ae (a : ℝ) (ha : 0 < a) (u : Lp H 2 (volume : Measure V)) :
    dilationMap a ha u =ᵐ[volume] dilationRepresentative a u :=
  (dilationRepresentative_memLp a ha u).coeFn_toLp

theorem dilationMap_norm (a : ℝ) (ha : 0 < a) (u : Lp H 2 (volume : Measure V)) :
    ‖dilationMap a ha u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq (𝕜 := ℂ), norm_sq (𝕜 := ℂ)]
  exact (integral_congr_ae ((dilationMap_ae a ha u).mono
    (fun _ hx => congrArg (fun v : H => ‖v‖ ^ 2) hx))).trans
      (dilationRepresentative_integral_sq a ha u)

theorem dilationMap_add (a : ℝ) (ha : 0 < a) (u v : Lp H 2 (volume : Measure V)) :
    dilationMap a ha (u + v) = dilationMap a ha u + dilationMap a ha v := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure V) (inv_ne_zero ha.ne')
  filter_upwards [dilationMap_ae a ha (u + v), dilationMap_ae a ha u, dilationMap_ae a ha v,
    Lp.coeFn_add (dilationMap a ha u) (dilationMap a ha v), hq.ae (Lp.coeFn_add u v)]
    with p hs hu hv hc hsum
  rw [hc, Pi.add_apply, hs, hu, hv]
  change (dilationAmplitude V a : ℂ) • (u + v) (a⁻¹ • p) =
    (dilationAmplitude V a : ℂ) • u (a⁻¹ • p) + (dilationAmplitude V a : ℂ) • v (a⁻¹ • p)
  rw [hsum, Pi.add_apply, smul_add]

theorem dilationMap_smul (a : ℝ) (ha : 0 < a) (c : ℂ) (u : Lp H 2 (volume : Measure V)) :
    dilationMap a ha (c • u) = c • dilationMap a ha u := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure V) (inv_ne_zero ha.ne')
  filter_upwards [dilationMap_ae a ha (c • u), dilationMap_ae a ha u,
    Lp.coeFn_smul c (dilationMap a ha u), hq.ae (Lp.coeFn_smul c u)] with p hs hu hc hsmul
  rw [hc, Pi.smul_apply, hs, hu]
  change (dilationAmplitude V a : ℂ) • (c • u) (a⁻¹ • p) =
    c • ((dilationAmplitude V a : ℂ) • u (a⁻¹ • p))
  rw [hsmul, Pi.smul_apply, smul_comm]

theorem dilationMap_inverse (a : ℝ) (ha : 0 < a) (u : Lp H 2 (volume : Measure V)) :
    dilationMap a ha (dilationMap a⁻¹ (inv_pos.mpr ha) u) = u := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure V) (inv_ne_zero ha.ne')
  filter_upwards [dilationMap_ae a ha (dilationMap a⁻¹ (inv_pos.mpr ha) u),
    hq.ae (dilationMap_ae a⁻¹ (inv_pos.mpr ha) u)] with p hout hin
  rw [hout]
  change (dilationAmplitude V a : ℂ) • dilationMap a⁻¹ (inv_pos.mpr ha) u (a⁻¹ • p) = u p
  rw [hin]
  change (dilationAmplitude V a : ℂ) • ((dilationAmplitude V a⁻¹ : ℂ) •
    u ((a⁻¹)⁻¹ • (a⁻¹ • p))) = u p
  have hscale : (a⁻¹)⁻¹ • (a⁻¹ • p) = p := by
    rw [inv_inv, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hA : dilationAmplitude V a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
  rw [hscale, smul_smul, show dilationAmplitude V a⁻¹ = (dilationAmplitude V a)⁻¹ from
    Real.inv_rpow ha.le _, ← Complex.ofReal_mul, mul_inv_cancel₀ hA, Complex.ofReal_one, one_smul]

/-- Normalized dilation as a unitary on Hilbert-valued L². -/
def dilation (a : ℝ) (ha : 0 < a) :
    Lp H 2 (volume : Measure V) ≃ₗᵢ[ℂ] Lp H 2 (volume : Measure V) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := dilationMap a ha
          map_add' := dilationMap_add a ha
          map_smul' := dilationMap_smul a ha }
      norm_map' := dilationMap_norm a ha }
    (fun u => ⟨dilationMap a⁻¹ (inv_pos.mpr ha) u, dilationMap_inverse a ha u⟩)

theorem dilation_ae (a : ℝ) (ha : 0 < a) (u : Lp H 2 (volume : Measure V)) :
    dilation a ha u =ᵐ[volume] fun p => (dilationAmplitude V a : ℂ) • u (a⁻¹ • p) :=
  dilationMap_ae a ha u

end MathPhys.L2
