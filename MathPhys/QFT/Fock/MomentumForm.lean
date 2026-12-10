module

public import MathPhys.QFT.Fock.EnergyField

/-!
# Momentum commutator forms

For `Bⱼ = a†(gⱼ) - a(gⱼ)`, the form
`Σⱼ (⟪Dⱼu,Bⱼv⟫ + ⟪Bⱼu,Dⱼv⟫)` is Hermitian and continuous in the
kinetic energy norm. When `Σⱼ‖gⱼ‖² ≤ 1/64`, its diagonal is bounded by
one quarter of that squared norm. This estimate uses only the number
bounds and the decomposition of the free energy.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

/-- The Hermitian form associated with the momentum–skew-field commutator. -/
def momentumForm (g : ι → OneParticleSpace) : MathPhys.Form Q :=
  MathPhys.Form.crossSum Finset.univ d.momentum (fun j => (d.skewMap (g j)).toLinearMap)

theorem momentumForm_hermitian (g : ι → OneParticleSpace) :
    (d.momentumForm g).IsHermitian := MathPhys.Form.crossSum_hermitian _ _ _

theorem skewMap_sum_sq_le (g : ι → OneParticleSpace) (u : Q) :
    (∑ j, ‖d.skewMap (g j) u‖ ^ 2) ≤
      4 * (∑ j, ‖g j‖ ^ 2) * ‖d.shiftedRoot u‖ ^ 2 := by
  calc
    _ ≤ ∑ j, (2 * ‖g j‖ * ‖d.shiftedRoot u‖) ^ 2 :=
      Finset.sum_le_sum (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (d.skewMap_bound (g j) u) 2)
    _ = _ := by
      simp only [mul_pow]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      norm_num

theorem momentumForm_diagonal_le (g : ι → OneParticleSpace) {δ : ℝ}
    (hδ : 0 < δ) (u : Q) :
    ‖d.momentumForm g u u‖ ≤ δ * (∑ j, ‖d.momentum j u‖ ^ 2) +
      (4 * δ⁻¹) * (∑ j, ‖g j‖ ^ 2) * ‖d.shiftedRoot u‖ ^ 2 := by
  have h := MathPhys.Form.crossSum_diagonal_le Finset.univ d.momentum
    (fun j => (d.skewMap (g j)).toLinearMap) u hδ
  change ‖d.momentumForm g u u‖ ≤ δ * (∑ j, ‖d.momentum j u‖ ^ 2) +
    δ⁻¹ * (∑ j, ‖d.skewMap (g j) u‖ ^ 2) at h
  apply h.trans
  have hb := mul_le_mul_of_nonneg_left (d.skewMap_sum_sq_le g u) (inv_nonneg.mpr hδ.le)
  convert add_le_add_left hb (δ * ∑ j, ‖d.momentum j u‖ ^ 2) using 1 <;> ring

/-- Small L² vector coefficients give a small perturbation of the energy norm. -/
theorem momentumForm_small (g : ι → OneParticleSpace)
    (hg : (∑ j, ‖g j‖ ^ 2) ≤ 1 / 64) (u : Q) :
    ‖d.momentumForm g u u‖ ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
  have h := d.momentumForm_diagonal_le g (by norm_num : (0 : ℝ) < 1 / 4) u
  norm_num only [one_div, inv_inv, mul_one] at h
  have hb : (4 * (4 : ℝ)) * (∑ j, ‖g j‖ ^ 2) ≤ 1 / 4 := by linarith
  have hp := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖d.shiftedRoot u‖)
  have he := d.momentum_shiftedRoot_sq u
  nlinarith only [h, hp, he]

/-- A simple bound that is useful for convergence of the smearing vectors. -/
theorem momentumForm_diagonal_bound (g : ι → OneParticleSpace) (u : Q) :
    ‖d.momentumForm g u u‖ ≤ 4 * (∑ j, ‖g j‖) * ‖u‖ ^ 2 := by
  have hb (j : ι) :
      ‖MathPhys.Form.cross (d.momentum j) (d.skewMap (g j)).toLinearMap u u‖ ≤
        4 * ‖g j‖ * ‖u‖ ^ 2 := by
    have h := MathPhys.Form.cross_diagonal_bound (d.momentum j)
      (d.skewMap (g j)).toLinearMap u
    change ‖MathPhys.Form.cross (d.momentum j) (d.skewMap (g j)).toLinearMap u u‖ ≤
      2 * ‖d.momentum j u‖ * ‖d.skewMap (g j) u‖ at h
    have hg := (d.skewMap_bound (g j) u).trans
      (mul_le_mul_of_nonneg_left (d.shiftedRoot_norm_le u) (by positivity))
    have hm := mul_le_mul (d.momentum_norm_le j u) hg (norm_nonneg _)
      (norm_nonneg _)
    have hm' := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ 2 * (‖d.momentum j u‖ * ‖d.skewMap (g j) u‖) := by
        simpa only [mul_assoc] using h
      _ ≤ 2 * (‖u‖ * (2 * ‖g j‖ * ‖u‖)) := hm'
      _ = _ := by ring
  calc
    _ = ‖∑ j, MathPhys.Form.cross (d.momentum j)
        (d.skewMap (g j)).toLinearMap u u‖ := by
      simp only [momentumForm, MathPhys.Form.crossSum, LinearMap.sum_apply]
    _ ≤ ∑ j, ‖MathPhys.Form.cross (d.momentum j)
        (d.skewMap (g j)).toLinearMap u u‖ := norm_sum_le _ _
    _ ≤ ∑ j, 4 * ‖g j‖ * ‖u‖ ^ 2 := Finset.sum_le_sum (fun j _ => hb j)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

end Fock.KineticEnergy
