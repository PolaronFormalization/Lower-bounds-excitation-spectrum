module

public import StrongCoupling.Analysis.Riesz.HeatMixture
public import StrongCoupling.Analysis.Riesz.HalfPower

/-!
# The Coulomb kernel as a convolution square

The convolution of `x ↦ 1/(2π²|x|²)` with itself is `x ↦ 1/(4π|x|)` away
from the origin. For a nonnegative measurable density, Tonelli's theorem
then identifies the squared potential integral with its Coulomb energy.
The diagonal has product measure zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Convolution
open MeasureTheory Set
open scoped ENNReal

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma rieszHeat_prefactor_cancel :
    ENNReal.ofReal (1 / Real.sqrt Real.pi) ^ (2 : ℕ) * ENNReal.ofReal Real.pi = 1 := by
  have he : (1 / Real.sqrt Real.pi) ^ 2 * Real.pi = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp [Real.pi_ne_zero]
  rw [← ENNReal.ofReal_pow (by positivity) 2,
    ← ENNReal.ofReal_mul (sq_nonneg _), he, ENNReal.ofReal_one]

/-- Exact extended convolution away from the origin, before any ordinary Fubini claim. -/
theorem lintegral_rieszKernel_product {x : ℝ³} (hx : x ≠ 0) :
    (∫⁻ y, ENNReal.ofReal (rieszKernel (x - y)) * ENNReal.ofReal (rieszKernel y)) =
      ENNReal.ofReal (coulombKernel x) := by
  have hm : Measurable (fun t : ℝ => (t, x)) := measurable_id.prodMk measurable_const
  have hh : Measurable (fun t : ℝ => heatKernel t x) := by
    simpa only [Function.comp_def] using measurable_heatKernel_joint.comp hm
  have hF : Measurable (fun t : ℝ => ENNReal.ofReal (heatKernel t x)) := by
    simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hh
  rw [lintegral_rieszKernel_product_eq_heat,
    lintegral_halfPower_sum
      (fun t : ℝ => ENNReal.ofReal (heatKernel t x)) hF,
    ← mul_assoc, rieszHeat_prefactor_cancel, one_mul,
    ← ofReal_coulombKernel_eq_heat hx]

private lemma measurable_rieszProduct (x : ℝ³) :
    Measurable (fun y => ENNReal.ofReal (rieszKernel (x - y)) *
      ENNReal.ofReal (rieszKernel y)) := by
  have hs : Measurable (fun y : ℝ³ => x - y) :=
    measurable_const.sub measurable_id
  have h₁ := ENNReal.measurable_ofReal.comp (measurable_rieszKernel.comp hs)
  have h₂ := ENNReal.measurable_ofReal.comp measurable_rieszKernel
  simpa only [Function.comp_def, Pi.mul_def] using h₁.mul h₂

private lemma toReal_rieszProduct (x y : ℝ³) :
    (ENNReal.ofReal (rieszKernel (x - y)) * ENNReal.ofReal (rieszKernel y)).toReal =
      rieszKernel (x - y) * rieszKernel y := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (rieszKernel_nonneg _),
    ENNReal.toReal_ofReal (rieszKernel_nonneg _)]

/-- Absolute ordinary integrability follows from the finite extended convolution. -/
theorem integrable_rieszKernel_product {x : ℝ³} (hx : x ≠ 0) :
    Integrable (fun y => rieszKernel (x - y) * rieszKernel y) volume := by
  have hi := integrable_toReal_of_lintegral_ne_top
    (measurable_rieszProduct x).aemeasurable
    (show (∫⁻ y, ENNReal.ofReal (rieszKernel (x - y)) *
      ENNReal.ofReal (rieszKernel y)) ≠ ⊤ by
      rw [lintegral_rieszKernel_product hx]
      exact ENNReal.ofReal_ne_top)
  simpa only [toReal_rieszProduct] using hi

/-- The identity `v * v = w`, with the Coulomb normalization. -/
theorem integral_rieszKernel_product {x : ℝ³} (hx : x ≠ 0) :
    (∫ y, rieszKernel (x - y) * rieszKernel y) = coulombKernel x := by
  have ht : ∀ᵐ y : ℝ³ ∂volume,
      ENNReal.ofReal (rieszKernel (x - y)) * ENNReal.ofReal (rieszKernel y) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have he := integral_toReal (measurable_rieszProduct x).aemeasurable ht
  simpa only [toReal_rieszProduct, lintegral_rieszKernel_product hx,
    ENNReal.toReal_ofReal (coulombKernel_nonneg x)] using he

/-- The convolution square of the order-one kernel equals the Coulomb kernel. -/
theorem convolution_rieszKernel_eq_coulombKernel {x : ℝ³} (hx : x ≠ 0) :
    (rieszKernel ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] rieszKernel) x = coulombKernel x := by
  change (∫ y, rieszKernel y * rieszKernel (x - y)) = _
  simpa only [mul_comm] using integral_rieszKernel_product hx

theorem lintegral_rieszKernel_shifted_product {y z : ℝ³}
    (hyz : y ≠ z) :
    (∫⁻ x, ENNReal.ofReal (rieszKernel (x - y)) *
      ENNReal.ofReal (rieszKernel (x - z))) =
        ENNReal.ofReal (coulombKernel (y - z)) := by
  have hm : Measurable (fun x : ℝ³ =>
      ENNReal.ofReal (rieszKernel (x - y)) * ENNReal.ofReal (rieszKernel (x - z))) :=
    (ENNReal.measurable_ofReal.comp (measurable_rieszKernel.comp
      (measurable_id.sub measurable_const))).mul
        (ENNReal.measurable_ofReal.comp (measurable_rieszKernel.comp
          (measurable_id.sub measurable_const)))
  have htr : MeasurePreserving (fun x : ℝ³ => x + z)
      (volume : Measure ℝ³) volume :=
    measurePreserving_add_right volume z
  rw [← htr.lintegral_comp hm]
  have he (x : ℝ³) :
      rieszKernel (x + z - y) = rieszKernel ((y - z) - x) := by
    unfold rieszKernel
    rw [show x + z - y = -((y - z) - x) by abel, norm_neg]
  simpa only [he, add_sub_cancel_right] using
    (lintegral_rieszKernel_product (sub_ne_zero.mpr hyz))

private def weightedDensity (ρ : ℝ³ → ℝ≥0∞)
    (x y : ℝ³) : ℝ≥0∞ :=
  ENNReal.ofReal (rieszKernel (x - y)) * ρ y

private lemma measurable_weightedDensity {ρ : ℝ³ → ℝ≥0∞}
    (hρ : Measurable ρ) : Measurable (Function.uncurry (weightedDensity ρ)) := by
  exact (ENNReal.measurable_ofReal.comp (measurable_rieszKernel.comp
    (measurable_fst.sub measurable_snd))).mul (hρ.comp measurable_snd)

/-- Exact nonnegative extended square pairing, requiring no prior integrability
of the density. The ordinary test identity follows by finiteness and `toReal`. -/
theorem lintegral_potential_sq_eq_coulombEnergy {ρ : ℝ³ → ℝ≥0∞}
    (hρ : Measurable ρ) :
    (∫⁻ x, (∫⁻ y, ENNReal.ofReal (rieszKernel (x - y)) * ρ y) ^ (2 : ℕ)) =
      ∫⁻ q : ℝ³ × ℝ³,
        (ρ q.1 * ρ q.2) * ENNReal.ofReal (coulombKernel (q.1 - q.2)) := by
  let P := ℝ³ × ℝ³
  let F : ℝ³ → P → ℝ≥0∞ := fun x q =>
    weightedDensity ρ x q.1 * weightedDensity ρ x q.2
  change (∫⁻ x, (∫⁻ y, weightedDensity ρ x y) ^ (2 : ℕ)) = _
  have hK := measurable_weightedDensity hρ
  have hfst : Measurable (fun p : ℝ³ × P => (p.1, p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hsnd : Measurable (fun p : ℝ³ × P => (p.1, p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hF : Measurable (Function.uncurry F) := by
    have hh := (hK.comp hfst).mul (hK.comp hsnd)
    simpa only [Function.comp_def, Function.uncurry_def, Pi.mul_def, F] using hh
  have hsq (x : ℝ³) :
      (∫⁻ y, weightedDensity ρ x y) ^ (2 : ℕ) = ∫⁻ q : P, F x q := by
    have hm := hK.of_uncurry_left (x := x)
    rw [show (volume : Measure P) =
      (volume : Measure ℝ³).prod volume from rfl, pow_two]
    exact (lintegral_prod_mul (μ := (volume : Measure ℝ³))
      (ν := (volume : Measure ℝ³)) hm.aemeasurable hm.aemeasurable).symm
  simp_rw [hsq]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr_ae
  have hdiag : ∀ᵐ q : P ∂volume.prod volume, q.1 ≠ q.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).measurableSet.compl).mpr
    exact Filter.Eventually.of_forall (fun y => by rw [ae_iff]; simp)
  filter_upwards [hdiag] with q hq
  have hm : Measurable (fun x : ℝ³ =>
      ENNReal.ofReal (rieszKernel (x - q.1)) * ENNReal.ofReal (rieszKernel (x - q.2))) :=
    (ENNReal.measurable_ofReal.comp (measurable_rieszKernel.comp
      (measurable_id.sub measurable_const))).mul
        (ENNReal.measurable_ofReal.comp (measurable_rieszKernel.comp
          (measurable_id.sub measurable_const)))
  calc
    (∫⁻ x, F x q) = ∫⁻ x, (ENNReal.ofReal (rieszKernel (x - q.1)) *
        ENNReal.ofReal (rieszKernel (x - q.2))) * (ρ q.1 * ρ q.2) := by
      apply lintegral_congr
      intro x
      dsimp [F, weightedDensity]
      ring
    _ = (∫⁻ x, ENNReal.ofReal (rieszKernel (x - q.1)) *
        ENNReal.ofReal (rieszKernel (x - q.2))) * (ρ q.1 * ρ q.2) :=
      lintegral_mul_const _ hm
    _ = _ := by rw [lintegral_rieszKernel_shifted_product hq, mul_comm]

end StrongCoupling.Analysis.Riesz
