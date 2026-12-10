module

public import MathPhys.QFT.Fock.DressingForm
public import MathPhys.Analysis.Forms.RelativeBound

/-!
# Smallness of the dressed kinetic correction

The momentum–annihilation terms are linear in the L² norms of their
coefficients, and the field squares are quadratic. Their explicit bound
is uniform over all kinetic energy realizations. A sufficiently small
coefficient family therefore gives a closed semibounded dressed form
on the original complete energy space.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

/-- A coefficient-only bound for the kinetic correction. -/
def dressingSize (g : ι → OneParticleSpace) : ℝ :=
  4 * (∑ j, ‖g j‖) + 4 * (∑ j, ‖g j‖ ^ 2)

theorem dressingCorrection_bound (g : ι → OneParticleSpace) (u : Q) :
    ‖d.dressingCorrection g u u‖ ≤ dressingSize g * ‖u‖ ^ 2 := by
  have ha (j : ι) : ‖d.annihilationMap (g j) u‖ ≤ ‖g j‖ * ‖u‖ :=
    (d.annihilationMap_bound (g j) u).trans
      (mul_le_mul_of_nonneg_left ((d.numberRoot_norm_le u).trans
        (d.shiftedRoot_norm_le u)) (norm_nonneg _))
  have hc (j : ι) :
      ‖⟪d.momentum j u, d.annihilationMap (g j) u⟫_ℂ +
        ⟪d.annihilationMap (g j) u, d.momentum j u⟫_ℂ‖ ≤
      2 * ‖g j‖ * ‖u‖ ^ 2 := by
    have h := MathPhys.Form.cross_diagonal_bound (d.momentum j)
      (d.annihilationMap (g j)).toLinearMap u
    have h' := mul_le_mul (d.momentum_norm_le j u) (ha j) (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ 2 * ‖d.momentum j u‖ * ‖d.annihilationMap (g j) u‖ := h
      _ = 2 * (‖d.momentum j u‖ * ‖d.annihilationMap (g j) u‖) := by ring
      _ ≤ 2 * (‖u‖ * (‖g j‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left h' (by norm_num)
      _ = _ := by ring
  have hs (j : ι) : ‖⟪d.fieldMap (g j) u, d.fieldMap (g j) u⟫_ℂ‖ ≤
      4 * ‖g j‖ ^ 2 * ‖u‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (d.fieldMap_bound (g j) u) 2
    calc
      _ ≤ ‖d.fieldMap (g j) u‖ ^ 2 := by
        simpa only [sq] using
          (norm_inner_le_norm (𝕜 := ℂ) (d.fieldMap (g j) u) (d.fieldMap (g j) u))
      _ ≤ (2 * ‖g j‖ * ‖u‖) ^ 2 := h
      _ = _ := by ring
  rw [dressingCorrection_apply]
  calc
    _ ≤ 2 * ‖∑ j, (⟪d.momentum j u, d.annihilationMap (g j) u⟫_ℂ +
        ⟪d.annihilationMap (g j) u, d.momentum j u⟫_ℂ)‖ +
        ‖∑ j, ⟪d.fieldMap (g j) u, d.fieldMap (g j) u⟫_ℂ‖ := by
      simpa only [norm_mul, Complex.norm_ofNat] using norm_add_le
        (2 * ∑ j, (⟪d.momentum j u, d.annihilationMap (g j) u⟫_ℂ +
          ⟪d.annihilationMap (g j) u, d.momentum j u⟫_ℂ))
        (∑ j, ⟪d.fieldMap (g j) u, d.fieldMap (g j) u⟫_ℂ)
    _ ≤ 2 * (∑ j, 2 * ‖g j‖ * ‖u‖ ^ 2) + ∑ j, 4 * ‖g j‖ ^ 2 * ‖u‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hc j))) (by norm_num))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hs j)))
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, dressingSize]
      ring

/-- All terms added to the free energy in the explicit dressed form. -/
def dressingInteraction (v : OneParticleSpace) (g : ι → OneParticleSpace) (c : ℝ) :
    MathPhys.Form Q := (d.fieldForm v + d.dressingCorrection g).shift d.energy.embedding c

theorem dressingInteraction_hermitian (v : OneParticleSpace) (g : ι → OneParticleSpace)
    (c : ℝ) : (d.dressingInteraction v g c).IsHermitian :=
  ((d.fieldForm_hermitian v).add (d.dressingCorrection_hermitian g)).shift d.energy.embedding c

theorem dressingInteraction_relative_bound (v : OneParticleSpace) (g : ι → OneParticleSpace)
    (c : ℝ) (hg : dressingSize g ≤ 1 / 4) (u : Q) :
    ‖d.dressingInteraction v g c u u‖ ≤ (1 / 2 : ℝ) * d.energy.form.diagonal u +
      (1 / 4 + 4 * ‖v‖ ^ 2 + |c|) * ‖d.energy.embedding u‖ ^ 2 := by
  have hl := d.fieldForm_relative_bound v (by norm_num : (0 : ℝ) < 1 / 4) u
  have hc := (d.dressingCorrection_bound g u).trans
    (mul_le_mul_of_nonneg_right hg (sq_nonneg ‖u‖))
  have hs : ‖(c : ℂ) * ⟪d.energy.embedding u, d.energy.embedding u⟫_ℂ‖ ≤
      |c| * ‖d.energy.embedding u‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h : ‖⟪d.energy.embedding u, d.energy.embedding u⟫_ℂ‖ ≤
        ‖d.energy.embedding u‖ ^ 2 := by
      simpa only [sq] using norm_inner_le_norm (𝕜 := ℂ)
        (d.energy.embedding u) (d.energy.embedding u)
    exact mul_le_mul_of_nonneg_left h (abs_nonneg c)
  have h := (norm_add_le (d.fieldForm v u u + d.dressingCorrection g u u)
    ((c : ℂ) * ⟪d.energy.embedding u, d.energy.embedding u⟫_ℂ)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hl hc)) hs)
  change ‖d.dressingInteraction v g c u u‖ ≤ _ at h
  norm_num only [one_div, inv_inv, mul_one] at h
  rw [d.energy.norm_sq] at h
  nlinarith only [h]

/-- Closedness and semiboundedness follow from the proved relative form bound. -/
def closedDressing (v : OneParticleSpace) (g : ι → OneParticleSpace) (c : ℝ)
    (hg : dressingSize g ≤ 1 / 4) : MathPhys.CoerciveForm Q Space :=
  d.energy.perturb (d.dressingInteraction v g c) (d.dressingInteraction_hermitian v g c)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by positivity) (d.dressingInteraction_relative_bound v g c hg)

@[simp] theorem closedDressing_form (v : OneParticleSpace) (g : ι → OneParticleSpace)
    (c : ℝ) (hg : dressingSize g ≤ 1 / 4) :
    (d.closedDressing v g c hg).form = d.dressingForm v g c := by
  ext u w
  simp only [closedDressing, MathPhys.EnergyForm.perturb_form, dressingInteraction,
    MathPhys.Form.shift_apply, LinearMap.add_apply, dressingForm_apply, add_assoc]

@[simp] theorem closedDressing_embedding (v : OneParticleSpace) (g : ι → OneParticleSpace)
    (c : ℝ) (hg : dressingSize g ≤ 1 / 4) :
    (d.closedDressing v g c hg).embedding = d.energy.embedding := rfl

end Fock.KineticEnergy
