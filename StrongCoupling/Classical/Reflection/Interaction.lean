module

public import StrongCoupling.Analysis.Riesz.Pairing
public import StrongCoupling.Analysis.Sobolev.PolarizationEnergy
public import StrongCoupling.Analysis.Sobolev.ReflectionIntegral
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Reflection.KernelGap

/-!
# Coulomb interaction under polarization

Reflecting both variables places the four quadrants on a common half-space.
Subtracting the two absolutely convergent integrals identifies a nonnegative
defect.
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
namespace StrongCoupling.Pekar

def quadrantIntegrand (n : ℝ³) (b : ℝ)
    (ρ : ℝ³ → ℝ)
    (q : ℝ³ × ℝ³) : ℝ :=
  ‖q.1 - q.2‖⁻¹ * (ρ q.1 * ρ q.2 +
      ρ (halfSpaceReflection n b q.1) * ρ (halfSpaceReflection n b q.2)) +
    ‖q.1 - halfSpaceReflection n b q.2‖⁻¹ *
      (ρ q.1 * ρ (halfSpaceReflection n b q.2) + ρ (halfSpaceReflection n b q.1) * ρ q.2)

private lemma reflection_norm_sub (n : ℝ³) (b : ℝ)
    (x y : ℝ³) :
    ‖halfSpaceReflection n b x - halfSpaceReflection n b y‖ = ‖x - y‖ := by
  simpa only [dist_eq_norm] using (halfSpaceReflection n b).isometry.dist_eq x y

private lemma reflection_cross_norm (n : ℝ³) (b : ℝ)
    (x y : ℝ³) :
    ‖halfSpaceReflection n b x - y‖ = ‖x - halfSpaceReflection n b y‖ := by
  have he := reflection_norm_sub n b x (halfSpaceReflection n b y)
  rw [halfSpaceReflection_involutive] at he
  exact he

theorem integrable_quadrantIntegrand (n : ℝ³)
    (b : ℝ) {ρ : ℝ³ → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    Integrable (quadrantIntegrand n b ρ)
      ((volume : Measure ℝ³).prod volume) := by
  let F : ℝ³ × ℝ³ → ℝ :=
    fun q => ρ q.1 * (‖q.1 - q.2‖⁻¹ * ρ q.2)
  have hi : Integrable F ((volume : Measure ℝ³).prod volume) :=
    integrable_real_coulombPairing h₁ h₁ h₃
  have hs := measurePreserving_halfSpaceReflection n b
  have hid := MeasurePreserving.id (volume : Measure ℝ³)
  have hleft := (hs.prod hid).integrable_comp_of_integrable hi
  have hright := (hid.prod hs).integrable_comp_of_integrable hi
  have hboth := (hs.prod hs).integrable_comp_of_integrable hi
  apply (hi.add (hboth.add (hright.add hleft))).congr
  filter_upwards [] with q
  change F q + (F (halfSpaceReflection n b q.1, halfSpaceReflection n b q.2) +
    (F (q.1, halfSpaceReflection n b q.2) + F (halfSpaceReflection n b q.1, q.2))) = _
  simp only [F, quadrantIntegrand]
  rw [reflection_norm_sub n b q.1 q.2, reflection_cross_norm n b q.1 q.2]
  ring

/-- The four reflected quadrants of the Coulomb integral, expressed using one half-space.
-/
theorem coulombPairing_eq_halfSpace_quadrants
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    {ρ : ℝ³ → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) =
      ∫ x in affinePositiveHalfSpace n b, ∫ y in affinePositiveHalfSpace n b,
        quadrantIntegrand n b ρ (x, y) := by
  let F : ℝ³ × ℝ³ → ℝ :=
    fun q => ρ q.1 * (‖q.1 - q.2‖⁻¹ * ρ q.2)
  have hi : Integrable F ((volume : Measure ℝ³).prod volume) :=
    integrable_real_coulombPairing h₁ h₁ h₃
  have hrow (x : ℝ³) : Integrable (fun y => F (x, y)) volume :=
    (integrable_real_coulombIntegrand h₁ h₃ x).const_mul (ρ x)
  have he : (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) = ∫ x, ∫ y, F (x, y) := by
    simp only [F, integral_const_mul]
  rw [he, integral_halfSpaceReflection_pair n hn b hi.integral_prod_left]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n b).measurableSet
  intro x _
  change (∫ y, F (x, y)) + (∫ y, F (halfSpaceReflection n b x, y)) =
    ∫ y in affinePositiveHalfSpace n b, quadrantIntegrand n b ρ (x, y)
  rw [integral_halfSpaceReflection_pair n hn b (hrow x),
    integral_halfSpaceReflection_pair n hn b (hrow (halfSpaceReflection n b x))]
  have hpair (z : ℝ³) : IntegrableOn
      (fun y => F (z, y) + F (z, halfSpaceReflection n b y))
      (affinePositiveHalfSpace n b) volume :=
    (integrable_halfSpaceReflection_pair n b (hrow z)).integrableOn
  rw [← integral_add (hpair x) (hpair (halfSpaceReflection n b x))]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n b).measurableSet
  intro y _
  simp only [F, quadrantIntegrand]
  rw [reflection_norm_sub n b x y, reflection_cross_norm n b x y]
  ring

end StrongCoupling.Pekar

end

section

open Classical
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace StrongCoupling.Pekar

lemma halfSpacePolarization_memLp (n : ℝ³) (b : ℝ)
    {ρ : ℝ³ → ℝ} (hρ : Measurable ρ)
    {p : ℝ≥0∞} (hp : MemLp ρ p volume) :
    MemLp (halfSpacePolarization n b ρ) p volume := by
  have hr : MemLp (fun x => ρ (halfSpaceReflection n b x)) p volume :=
    hp.comp_measurePreserving (measurePreserving_halfSpaceReflection n b)
  apply (hp.norm.add hr.norm).mono' (measurable_halfSpacePolarization n b hρ).aestronglyMeasurable
  filter_upwards [] with x
  change ‖halfSpacePolarization n b ρ x‖ ≤ ‖ρ x‖ + ‖ρ (halfSpaceReflection n b x)‖
  unfold halfSpacePolarization
  split_ifs <;> rcases le_total (ρ x) (ρ (halfSpaceReflection n b x)) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (norm_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (norm_nonneg _)

lemma halfSpacePolarization_reflected_pair_difference (n : ℝ³)
    (hn : ‖n‖ = 1) (b : ℝ) (ρ : ℝ³ → ℝ)
    (x : ℝ³) (hx : x ∈ affinePositiveHalfSpace n b) :
    halfSpacePolarization n b ρ x - halfSpacePolarization n b ρ (halfSpaceReflection n b x) =
      |ρ x - ρ (halfSpaceReflection n b x)| := by
  have hs := (halfSpaceReflection_mem_negative_iff n hn b x).mpr hx
  have hnot : halfSpaceReflection n b x ∉ affinePositiveHalfSpace n b := by
    change ¬ b < inner ℝ n (halfSpaceReflection n b x)
    change inner ℝ n (halfSpaceReflection n b x) < b at hs
    linarith
  simp only [halfSpacePolarization, ite_eq_left hx, ite_eq_right hnot,
    halfSpaceReflection_involutive n b x]
  rw [min_comm]
  simpa only [abs_sub_comm] using
    (max_sub_min_eq_abs (ρ x) (ρ (halfSpaceReflection n b x)))

def interactionDefect (n : ℝ³) (b : ℝ)
    (ρ : ℝ³ → ℝ)
    (q : ℝ³ × ℝ³) : ℝ :=
  (‖q.1 - q.2‖⁻¹ - ‖q.1 - halfSpaceReflection n b q.2‖⁻¹) *
    (|ρ q.1 - ρ (halfSpaceReflection n b q.1)| *
      |ρ q.2 - ρ (halfSpaceReflection n b q.2)| -
      (ρ q.1 - ρ (halfSpaceReflection n b q.1)) *
        (ρ q.2 - ρ (halfSpaceReflection n b q.2)))

theorem quadrantIntegrand_polarization_difference
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    (ρ : ℝ³ → ℝ) (x y : ℝ³)
    (hx : x ∈ affinePositiveHalfSpace n b) (hy : y ∈ affinePositiveHalfSpace n b) :
    quadrantIntegrand n b (halfSpacePolarization n b ρ) (x, y) -
      quadrantIntegrand n b ρ (x, y) =
        (1 / 2 : ℝ) * interactionDefect n b ρ (x, y) := by
  unfold quadrantIntegrand
  rw [twoPointPolarization_identity, twoPointPolarization_identity]
  rw [halfSpacePolarization_reflected_pair_sum n hn b ρ x,
    halfSpacePolarization_reflected_pair_sum n hn b ρ y,
    halfSpacePolarization_reflected_pair_difference n hn b ρ x hx,
    halfSpacePolarization_reflected_pair_difference n hn b ρ y hy]
  unfold interactionDefect
  ring

theorem integrableOn_interactionDefect
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    {ρ : ℝ³ → ℝ} (hρ : Measurable ρ)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    IntegrableOn (interactionDefect n b ρ)
      (affinePositiveHalfSpace n b ×ˢ affinePositiveHalfSpace n b)
      ((volume : Measure ℝ³).prod volume) := by
  have hi := (integrable_quadrantIntegrand n b
    (halfSpacePolarization_memLp n b hρ h₁) (halfSpacePolarization_memLp n b hρ h₃)).sub
      (integrable_quadrantIntegrand n b h₁ h₃)
  apply (hi.integrableOn.const_mul 2).congr
  filter_upwards [ae_restrict_mem ((isOpen_affinePositiveHalfSpace n b).measurableSet.prod
    (isOpen_affinePositiveHalfSpace n b).measurableSet)] with q hq
  have he := quadrantIntegrand_polarization_difference n hn b ρ q.1 q.2 hq.1 hq.2
  change 2 * (quadrantIntegrand n b (halfSpacePolarization n b ρ) q -
    quadrantIntegrand n b ρ q) = _
  nlinarith [he]

theorem coulombPairing_polarization_difference
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    {ρ : ℝ³ → ℝ} (hρ : Measurable ρ)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (∫ x, halfSpacePolarization n b ρ x *
      ∫ y, ‖x - y‖⁻¹ * halfSpacePolarization n b ρ y) -
      (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) =
      (1 / 2 : ℝ) * ∫ x in affinePositiveHalfSpace n b,
        ∫ y in affinePositiveHalfSpace n b, interactionDefect n b ρ (x, y) := by
  let H := affinePositiveHalfSpace n b
  let ν : Measure ℝ³ := volume.restrict H
  have hiP : Integrable (quadrantIntegrand n b (halfSpacePolarization n b ρ))
      (ν.prod ν) := by
    rw [show ν.prod ν = ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact (integrable_quadrantIntegrand n b
      (halfSpacePolarization_memLp n b hρ h₁) (halfSpacePolarization_memLp n b hρ h₃)).integrableOn
  have hi : Integrable (quadrantIntegrand n b ρ) (ν.prod ν) := by
    rw [show ν.prod ν = ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact (integrable_quadrantIntegrand n b h₁ h₃).integrableOn
  have hd : Integrable (interactionDefect n b ρ) (ν.prod ν) := by
    rw [show ν.prod ν = ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact integrableOn_interactionDefect n hn b hρ h₁ h₃
  rw [coulombPairing_eq_halfSpace_quadrants n hn b
      (halfSpacePolarization_memLp n b hρ h₁) (halfSpacePolarization_memLp n b hρ h₃),
    coulombPairing_eq_halfSpace_quadrants n hn b h₁ h₃]
  change (∫ x, ∫ y, quadrantIntegrand n b (halfSpacePolarization n b ρ) (x, y) ∂ν ∂ν) -
    (∫ x, ∫ y, quadrantIntegrand n b ρ (x, y) ∂ν ∂ν) =
    (1 / 2 : ℝ) * ∫ x, ∫ y, interactionDefect n b ρ (x, y) ∂ν ∂ν
  rw [← integral_prod _ hiP, ← integral_prod _ hi, ← integral_sub hiP hi,
    ← integral_prod _ hd, ← integral_const_mul]
  apply integral_congr_ae
  rw [show ν.prod ν = ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
    from Measure.prod_restrict H H]
  filter_upwards [ae_restrict_mem ((isOpen_affinePositiveHalfSpace n b).measurableSet.prod
    (isOpen_affinePositiveHalfSpace n b).measurableSet)] with q hq
  exact quadrantIntegrand_polarization_difference n hn b ρ q.1 q.2 hq.1 hq.2

lemma interactionDefect_nonneg
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    (ρ : ℝ³ → ℝ) (x y : ℝ³)
    (hx : x ∈ affinePositiveHalfSpace n b) (hy : y ∈ affinePositiveHalfSpace n b) :
    0 ≤ interactionDefect n b ρ (x, y) := by
  by_cases hxy : x = y
  · subst y
    dsimp only [interactionDefect]
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    simp only [sub_self, mul_zero, le_refl]
  · exact mul_nonneg (halfSpaceReflection_coulomb_kernel_gap_pos n hn b hx hy hxy).le
      (polarization_sign_defect_nonneg _ _)

theorem coulombPairing_le_polarization
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    {ρ : ℝ³ → ℝ} (hρ : Measurable ρ)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) ≤
      ∫ x, halfSpacePolarization n b ρ x *
        ∫ y, ‖x - y‖⁻¹ * halfSpacePolarization n b ρ y := by
  have hnested : 0 ≤ ∫ x in affinePositiveHalfSpace n b,
      ∫ y in affinePositiveHalfSpace n b, interactionDefect n b ρ (x, y) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n b).measurableSet] with x hx
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n b).measurableSet] with y hy
    exact interactionDefect_nonneg n hn b ρ x y hx hy
  have he := coulombPairing_polarization_difference n hn b hρ h₁ h₃
  linarith

end StrongCoupling.Pekar

end
