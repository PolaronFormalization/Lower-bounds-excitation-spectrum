module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import StrongCoupling.Analysis.Riesz.RadialIntegration
public import StrongCoupling.Analysis.Sobolev

/-!
# The exact spatial integral of the reciprocal quadratic weight squared
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

private lemma integrable_radialSobolevDensity :
    Integrable (fun r : ℝ => r ^ 2 / (1 + r ^ 2) ^ 2) volume := by
  apply integrable_inv_one_add_sq.mono'
    (show AEStronglyMeasurable (fun r : ℝ => r ^ 2 / (1 + r ^ 2) ^ 2) volume from
      ((continuous_id.pow 2).div
        ((continuous_const.add (continuous_id.pow 2)).pow 2)
        (fun r : ℝ => by
          change (1 + r ^ 2) ^ 2 ≠ 0
          positivity)).aestronglyMeasurable)
  exact Eventually.of_forall (fun r => by
    have hD : 0 < 1 + r ^ 2 := by positivity
    have hq : 0 ≤ r ^ 2 / (1 + r ^ 2) ^ 2 := div_nonneg (sq_nonneg r) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hq]
    have hb : r ^ 2 / (1 + r ^ 2) ^ 2 ≤ 1 / (1 + r ^ 2) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hD) hD).mpr
      nlinarith [sq_nonneg r]
    simpa only [one_div] using hb)

private lemma hasDerivAt_radialSobolevPrimitive (r : ℝ) :
    HasDerivAt (fun r : ℝ => (Real.arctan r - r / (1 + r ^ 2)) / 2)
      (r ^ 2 / (1 + r ^ 2) ^ 2) r := by
  have hD : 1 + r ^ 2 ≠ 0 := by positivity
  have hq := (hasDerivAt_id r).div
    ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).pow 2)) hD
  have hp := ((Real.hasDerivAt_arctan r).sub hq).div_const 2
  simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one, zero_add] at hp
  convert hp using 1
  field_simp [hD]
  ring

private lemma tendsto_radialSobolevRatio :
    Tendsto (fun r : ℝ => r / (1 + r ^ 2)) atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have ht := hi.div ((hi.pow 2).const_add 1) (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0)
  have he (r : ℝ) : r / (1 + r ^ 2) = r⁻¹ / (1 + (r⁻¹) ^ 2) := by
    by_cases hr : r = 0
    · simp [hr]
    · field_simp [hr, show 1 + r ^ 2 ≠ 0 by positivity]
      ring
  have hdiv : ((fun r : ℝ => r⁻¹) / (fun r : ℝ => 1 + (r⁻¹) ^ 2)) =
      (fun r : ℝ => r⁻¹ / (1 + (r⁻¹) ^ 2)) := by funext r; rfl
  rw [hdiv] at ht
  rw [funext he]
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, zero_div] using ht

/-- The radial scalar integral is exactly pi/4, with an explicit primitive. -/
lemma integral_Ioi_radialSobolevDensity :
    (∫ r in Ioi (0 : ℝ), r ^ 2 / (1 + r ^ 2) ^ 2) = Real.pi / 4 := by
  have ha := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have ht := (ha.sub tendsto_radialSobolevRatio).div_const 2
  have hlimit : Tendsto (fun r : ℝ => (Real.arctan r - r / (1 + r ^ 2)) / 2)
      atTop (𝓝 (Real.pi / 4)) := by
    convert ht using 1
    ring_nf
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (fun r _ => hasDerivAt_radialSobolevPrimitive r)
    integrable_radialSobolevDensity.integrableOn hlimit
  simpa only [Real.arctan_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_div, sub_zero] using he

lemma integrable_inverseQuadraticWeightSq :
    Integrable (fun k : ℝ³ => ((1 + ‖k‖ ^ 2) ^ 2)⁻¹) volume := by
  have hi := integrable_rpow_neg_one_add_norm_sq
    (E := ℝ³) (μ := volume) (r := (4 : ℝ))
    (by norm_num)
  apply hi.congr
  exact Eventually.of_forall (fun k => by
    change (1 + ‖k‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖k‖ ^ 2) ^ 2)⁻¹
    rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_two])

/-- Taking real parts gives the radial integration formula for real functions. -/
lemma integral_radial_spatial_real (F : ℝ → ℝ)
    (hF : Integrable (fun x : ℝ³ => F ‖x‖) volume) :
    (∫ x : ℝ³, F ‖x‖) =
      (4 * Real.pi) * ∫ r in Ioi (0 : ℝ), r ^ 2 * F r := by
  have hscalar (a b : ℝ) : a • (b : ℂ) = ((a * b : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply, smul_eq_mul] using
      (Complex.ofRealCLM.map_smul a b).symm
  have hinner : (∫ r in Ioi (0 : ℝ), r ^ 2 • (F r : ℂ)) =
      ((∫ r in Ioi (0 : ℝ), r ^ 2 * F r : ℝ) : ℂ) := by
    simp_rw [hscalar]
    exact integral_complex_ofReal
  have he := integral_radial_spatial (fun r => (F r : ℂ)) hF.ofReal
  rw [integral_complex_ofReal, hinner, hscalar] at he
  exact Complex.ofReal_injective he

/-- The exact pi-squared mass of the reciprocal quadratic Fourier weight. -/
theorem integral_inverseQuadraticWeightSq :
    (∫ k : ℝ³, ((1 + ‖k‖ ^ 2) ^ 2)⁻¹) = Real.pi ^ 2 := by
  calc
    _ = (4 * Real.pi) * (∫ r in Ioi (0 : ℝ), r ^ 2 * ((1 + r ^ 2) ^ 2)⁻¹) :=
      integral_radial_spatial_real (fun r => ((1 + r ^ 2) ^ 2)⁻¹)
        integrable_inverseQuadraticWeightSq
    _ = Real.pi ^ 2 := by
      simp_rw [← div_eq_mul_inv]
      rw [integral_Ioi_radialSobolevDensity]
      ring

end StrongCoupling.Analysis.Sobolev

end
