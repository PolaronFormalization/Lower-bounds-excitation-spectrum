module

public import StrongCoupling.Analysis.Riesz.Energy

/-!
# The optimal classical field for a fixed electron density

For an electron wave function in L² ∩ L⁶, the density belongs to L¹ ∩ L³.
Its Riesz potential is the unique minimizer of the field-dependent part
of the Pekar functional. The minimum is the negative Coulomb energy with
the factor `1/(4π)`. These statements use no choice of weak derivative
coordinates and apply before adding the electron kinetic energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace StrongCoupling.Pekar

open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ volume

/-- The density of an electron wave function. -/
def density (u : L²₃) (x : ℝ³) : ℝ := ‖u x‖ ^ 2

theorem density_nonneg (u : L²₃) (x : ℝ³) : 0 ≤ density u x := sq_nonneg _

theorem measurable_density (u : L²₃) : Measurable (density u) :=
  (Lp.stronglyMeasurable u).measurable.norm.pow_const (2 : ℕ)

theorem memLp_density_one (u : L²₃) : MemLp (density u) 1 volume := by
  exact memLp_one_iff_integrable.mpr
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u))

theorem integral_density (u : L²₃) : (∫ x, density u x) = ‖u‖ ^ 2 :=
  (MathPhys.L2.norm_sq (𝕜 := ℂ) u).symm

variable (u : L²₃) (h₆ : MemLp u 6 volume)

include h₆ in
theorem memLp_density_three : MemLp (density u) 3 volume := by
  have h := h₆.norm_rpow_div 2
  have hp : (6 / 2 : ℝ≥0∞) = 3 := by
    have hc : ((6 / 2 : ℝ≥0) : ℝ≥0∞) = (6 / 2 : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
      norm_num
    rw [← hc, show (6 / 2 : ℝ≥0) = 3 by norm_num]
    norm_num
  rw [hp] at h
  change MemLp (fun x => ‖u x‖ ^ 2) 3 volume
  simpa [Real.rpow_ofNat] using h

include h₆ in
theorem integrable_densityField_ae :
    ∀ᵐ x ∂volume, Integrable (fun y => rieszKernel (x - y) * density u y) volume :=
  integrable_potential_ae (measurable_density u) (density_nonneg u) (memLp_density_one u)
    (memLp_density_three u h₆)

/-- The potential of `|u|²` as an element of the complex Hilbert space. -/
def densityField : L²₃ :=
  ((potential_energy (measurable_density u) (density_nonneg u) (memLp_density_one u)
    (memLp_density_three u h₆)).1.ofReal (K := ℂ)).toLp
      (fun x => (potential (density u) x : ℂ))

theorem densityField_ae : densityField u h₆ =ᵐ[volume]
    (fun x => ((∫ y, rieszKernel (x - y) * density u y : ℝ) : ℂ)) :=
  MemLp.coeFn_toLp _

/-- The Riesz normalization fixes the coefficient in the Pekar–Choquard functional. -/
theorem norm_densityField_sq :
    ‖densityField u h₆‖ ^ 2 =
      1 / (4 * Real.pi) * ∫ x, density u x * ∫ y, ‖x - y‖⁻¹ * density u y := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  refine Eq.trans ?_ (potential_energy (measurable_density u) (density_nonneg u)
    (memLp_density_one u) (memLp_density_three u h₆)).2
  apply integral_congr_ae
  filter_upwards [densityField_ae u h₆] with x hx
  rw [hx, Complex.norm_real]
  rfl

/-- The field-dependent contribution to the joint energy at fixed `u`. -/
def fieldContribution (η : L²₃) : ℝ :=
  ‖η‖ ^ 2 - 2 * (⟪η, densityField u h₆⟫_ℂ).re

theorem fieldContribution_eq_sub (η : L²₃) :
    fieldContribution u h₆ η = ‖η - densityField u h₆‖ ^ 2 - ‖densityField u h₆‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), add_sub_cancel_right]
  rfl

theorem fieldContribution_minimum :
    IsLeast (Set.range (fieldContribution u h₆)) (-‖densityField u h₆‖ ^ 2) := by
  constructor
  · exact ⟨densityField u h₆, by simp [fieldContribution_eq_sub]⟩
  · rintro _ ⟨η, rfl⟩
    rw [fieldContribution_eq_sub]
    linarith [sq_nonneg ‖η - densityField u h₆‖]

theorem fieldContribution_eq_minimum_iff (η : L²₃) :
    fieldContribution u h₆ η = -‖densityField u h₆‖ ^ 2 ↔ η = densityField u h₆ := by
  rw [fieldContribution_eq_sub, sub_eq_iff_eq_add, neg_add_cancel]
  simp [sub_eq_zero]

/-- Minimization over the field subtracts precisely the Coulomb energy. -/
theorem sInf_fieldContribution :
    sInf (Set.range (fieldContribution u h₆)) =
      -(1 / (4 * Real.pi) * ∫ x, density u x * ∫ y, ‖x - y‖⁻¹ * density u y) := by
  rw [(fieldContribution_minimum u h₆).csInf_eq, norm_densityField_sq]

end StrongCoupling.Pekar
