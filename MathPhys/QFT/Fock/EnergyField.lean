module

public import MathPhys.QFT.Fock.KineticEnergy
public import MathPhys.QFT.Fock.Operators
public import MathPhys.Analysis.Forms.Cross

/-!
# Field operators on a kinetic energy domain

Creation and annihilation restrict to bounded maps from a kinetic energy
space to Fock space. Their Hermitian field form has arbitrarily small
relative form bound, with an explicit remainder depending on the L² norm
of its smearing vector. The skew field is used in momentum commutators.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

theorem numberRoot_norm_le (u : Q) : ‖d.numberRoot u‖ ≤ ‖d.shiftedRoot u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [d.shiftedRoot_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Creation as a bounded map from the energy space. -/
def creationMap (f : OneParticleSpace) : Q →L[ℂ] Space :=
  ((creationOnRoot f).comp d.numberInput).mkContinuous ‖f‖ (fun u =>
    (creationOnRoot_norm_le f (d.numberInput u)).trans
      (mul_le_mul_of_nonneg_left (d.shiftedRoot_norm_le u) (norm_nonneg f)))

/-- Annihilation as a bounded map from the energy space. -/
def annihilationMap (f : OneParticleSpace) : Q →L[ℂ] Space :=
  ((annihilationOnRoot f).comp d.numberInput).mkContinuous ‖f‖ (fun u =>
    (annihilationOnRoot_norm_le f (d.numberInput u)).trans
      (mul_le_mul_of_nonneg_left ((d.numberRoot_norm_le u).trans
        (d.shiftedRoot_norm_le u)) (norm_nonneg f)))

@[simp] theorem creationMap_apply (f : OneParticleSpace) (u : Q) :
    d.creationMap f u = creationOnRoot f (d.numberInput u) := rfl

@[simp] theorem annihilationMap_apply (f : OneParticleSpace) (u : Q) :
    d.annihilationMap f u = annihilationOnRoot f (d.numberInput u) := rfl

theorem creationMap_bound (f : OneParticleSpace) (u : Q) :
    ‖d.creationMap f u‖ ≤ ‖f‖ * ‖d.shiftedRoot u‖ :=
  creationOnRoot_norm_le f (d.numberInput u)

theorem annihilationMap_bound (f : OneParticleSpace) (u : Q) :
    ‖d.annihilationMap f u‖ ≤ ‖f‖ * ‖d.numberRoot u‖ :=
  annihilationOnRoot_norm_le f (d.numberInput u)

theorem creationMap_pairing (f : OneParticleSpace) (u v : Q) :
    ⟪d.creationMap f u, d.energy.embedding v⟫_ℂ =
      ⟪d.energy.embedding u, d.annihilationMap f v⟫_ℂ := by
  simpa only [creationMap_apply, annihilationMap_apply, d.numberInput_coe] using creationOnRoot_pairing f
    (d.numberInput u) (d.numberInput v)

/-- The skew field `a†(f) - a(f)` on the energy domain. -/
def skewMap (f : OneParticleSpace) : Q →L[ℂ] Space :=
  d.creationMap f - d.annihilationMap f

theorem skewMap_bound (f : OneParticleSpace) (u : Q) :
    ‖d.skewMap f u‖ ≤ 2 * ‖f‖ * ‖d.shiftedRoot u‖ := by
  have ha := (d.annihilationMap_bound f u).trans
    (mul_le_mul_of_nonneg_left (d.numberRoot_norm_le u) (norm_nonneg f))
  exact (norm_sub_le _ _).trans
    ((add_le_add (d.creationMap_bound f u) ha).trans_eq (by ring))

/-- The ordinary field form, expressed by its annihilation pairing. -/
def fieldForm (f : OneParticleSpace) : MathPhys.Form Q :=
  MathPhys.Form.cross d.energy.embedding.toLinearMap (d.annihilationMap f).toLinearMap

theorem fieldForm_hermitian (f : OneParticleSpace) : (d.fieldForm f).IsHermitian :=
  MathPhys.Form.cross_hermitian _ _

/-- The form equals the pairing with the actual creation-plus-annihilation field. -/
theorem fieldForm_apply (f : OneParticleSpace) (u v : Q) :
    d.fieldForm f u v =
      ⟪d.energy.embedding u, d.creationMap f v + d.annihilationMap f v⟫_ℂ := by
  have hc := congrArg (starRingEnd ℂ) (d.creationMap_pairing f v u)
  simp only [inner_conj_symm] at hc
  change ⟪d.energy.embedding u, d.annihilationMap f v⟫_ℂ +
    ⟪d.annihilationMap f u, d.energy.embedding v⟫_ℂ = _
  rw [inner_add_right, ← hc, add_comm]

theorem fieldForm_diagonal_bound (f : OneParticleSpace) (u : Q) :
    ‖d.fieldForm f u u‖ ≤
      2 * ‖f‖ * ‖d.energy.embedding u‖ * ‖d.numberRoot u‖ := by
  apply (MathPhys.Form.cross_diagonal_bound d.energy.embedding.toLinearMap
    (d.annihilationMap f).toLinearMap u).trans
  convert mul_le_mul_of_nonneg_left (d.annihilationMap_bound f u)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (d.energy.embedding u))) using 1
    ; ring

/-- The field has relative form bound zero with respect to the free energy. -/
theorem fieldForm_relative_bound (f : OneParticleSpace) {δ : ℝ} (hδ : 0 < δ) (u : Q) :
    ‖d.fieldForm f u u‖ ≤ δ * d.energy.form.diagonal u +
      δ⁻¹ * ‖f‖ ^ 2 * ‖d.energy.embedding u‖ ^ 2 := by
  have hs : 2 * ‖d.numberRoot u‖ * (‖f‖ * ‖d.energy.embedding u‖) ≤
      δ * ‖d.numberRoot u‖ ^ 2 + δ⁻¹ * (‖f‖ * ‖d.energy.embedding u‖) ^ 2 :=
    two_mul_le_add_mul_sq hδ
  calc
    _ ≤ 2 * ‖f‖ * ‖d.energy.embedding u‖ * ‖d.numberRoot u‖ :=
      d.fieldForm_diagonal_bound f u
    _ ≤ δ * ‖d.numberRoot u‖ ^ 2 + δ⁻¹ * ‖f‖ ^ 2 * ‖d.energy.embedding u‖ ^ 2 := by
      nlinarith only [hs]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (d.numberRoot_sq_le u) hδ.le) le_rfl

end Fock.KineticEnergy
