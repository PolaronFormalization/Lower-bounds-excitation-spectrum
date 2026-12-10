module

public import MathPhys.QFT.Fock.MomentumForm
public import MathPhys.QFT.Fock.Field
public import MathPhys.Analysis.Forms.Shift

/-!
# Explicit forms after a coherent displacement

The kinetic correction consists of a momentum–annihilation cross form
and the squares of ordinary fields. Adding a regular field and a scalar
gives the explicit form used for dressing transformations. This algebraic
construction is independent of the interaction coefficient or a specific
Hamiltonian; its identification with a displacement is a separate theorem.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

/-- The ordinary field as a bounded map from the energy space. -/
def fieldMap (f : OneParticleSpace) : Q →L[ℂ] Space :=
  d.creationMap f + d.annihilationMap f

@[simp] theorem fieldMap_apply (f : OneParticleSpace) (u : Q) :
    d.fieldMap f u = field f (d.numberInput u) := rfl

theorem fieldMap_bound (f : OneParticleSpace) (u : Q) :
    ‖d.fieldMap f u‖ ≤ 2 * ‖f‖ * ‖u‖ := by
  have ha := (d.annihilationMap_bound f u).trans
    (mul_le_mul_of_nonneg_left ((d.numberRoot_norm_le u).trans
      (d.shiftedRoot_norm_le u)) (norm_nonneg f))
  have hc := (d.creationMap_bound f u).trans
    (mul_le_mul_of_nonneg_left (d.shiftedRoot_norm_le u) (norm_nonneg f))
  exact (norm_add_le _ _).trans ((add_le_add hc ha).trans_eq (by ring))

/-- Momentum–annihilation terms and the field squares. -/
def dressingCorrection (g : ι → OneParticleSpace) : MathPhys.Form Q :=
  (2 : ℂ) • MathPhys.Form.crossSum Finset.univ d.momentum
    (fun j => (d.annihilationMap (g j)).toLinearMap) +
      ∑ j, MathPhys.Form.pullbackInner (d.fieldMap (g j))

theorem dressingCorrection_apply (g : ι → OneParticleSpace) (u v : Q) :
    d.dressingCorrection g u v =
      2 * (∑ j, (⟪d.momentum j u, d.annihilationMap (g j) v⟫_ℂ +
        ⟪d.annihilationMap (g j) u, d.momentum j v⟫_ℂ)) +
      ∑ j, ⟪d.fieldMap (g j) u, d.fieldMap (g j) v⟫_ℂ := by
  simp only [dressingCorrection, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, MathPhys.Form.crossSum_apply, MathPhys.Form.pullbackInner_apply,
    ContinuousLinearMap.coe_coe, smul_eq_mul]

theorem dressingCorrection_hermitian (g : ι → OneParticleSpace) :
    (d.dressingCorrection g).IsHermitian := by
  intro u v
  simp only [dressingCorrection_apply, star_add, star_mul, star_sum, Complex.star_def,
    map_ofNat, inner_conj_symm]
  congr 1
  rw [mul_comm (2 : ℂ)]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => add_comm _ _)

/-- The commutator restores the full field in the kinetic cross term. -/
theorem dressingCorrection_add_momentumForm (g : ι → OneParticleSpace) (u v : Q) :
    d.dressingCorrection g u v + d.momentumForm g u v =
      (∑ j, (⟪d.momentum j u, d.fieldMap (g j) v⟫_ℂ +
        ⟪d.fieldMap (g j) u, d.momentum j v⟫_ℂ)) +
      ∑ j, ⟪d.fieldMap (g j) u, d.fieldMap (g j) v⟫_ℂ := by
  simp only [dressingCorrection_apply, momentumForm, MathPhys.Form.crossSum_apply,
    fieldMap, skewMap, add_apply, sub_apply,
    ContinuousLinearMap.coe_coe, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The explicit displaced energy form, with a regular interaction and scalar. -/
def dressingForm (v : OneParticleSpace) (g : ι → OneParticleSpace) (c : ℝ) : MathPhys.Form Q :=
  (d.energy.form + d.fieldForm v + d.dressingCorrection g).shift d.energy.embedding c

theorem dressingForm_hermitian (v : OneParticleSpace) (g : ι → OneParticleSpace) (c : ℝ) :
    (d.dressingForm v g c).IsHermitian :=
  ((d.energy.hermitian.add (d.fieldForm_hermitian v)).add
    (d.dressingCorrection_hermitian g)).shift d.energy.embedding c

theorem dressingForm_apply (v : OneParticleSpace) (g : ι → OneParticleSpace) (c : ℝ)
    (u w : Q) :
    d.dressingForm v g c u w = d.energy.form u w + d.fieldForm v u w +
      d.dressingCorrection g u w + (c : ℂ) * ⟪d.energy.embedding u, d.energy.embedding w⟫_ℂ := rfl

end Fock.KineticEnergy
