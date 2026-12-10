module

public import MathPhys.Analysis.Forms.Coercive
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Tactic.FieldSimp

/-!
# The energy Hilbert space of a closed form

The shifted positive form defines an inner product on a copy of the form
domain. Its norm is equivalent to the original energy-space norm by the
two coercivity bounds. Consequently it is complete whenever the original
energy space is complete, expressing closedness of the form.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology

namespace MathPhys.CoerciveForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (q : CoerciveForm Q H)

/-- The form domain equipped below with the shifted energy inner product. -/
def EnergySpace (_d : CoerciveForm Q H) : Type _ := Q

instance energyAddCommGroup : AddCommGroup (EnergySpace q) := inferInstanceAs (AddCommGroup Q)
instance energyModule : Module ℂ (EnergySpace q) := inferInstanceAs (Module ℂ Q)

/-- Linear coordinates in the original energy-space carrier. -/
def energyCoordinates : EnergySpace q ≃ₗ[ℂ] Q := LinearEquiv.refl ℂ Q

@[instance_reducible]
def energyCore : InnerProductSpace.Core ℂ (EnergySpace q) where
  inner u v := shifted q (energyCoordinates q u) (energyCoordinates q v)
  conj_inner_symm u v := (shifted_hermitian q _ _).symm
  re_inner_nonneg u := (mul_nonneg q.lower_pos.le (sq_nonneg _)).trans (shifted_lower q _)
  add_left u v w := by simp only [map_add,LinearMap.add_apply]
  smul_left u v r := by simp only [map_smulₛₗ,LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul]
  definite u hu := by
    have hl := shifted_lower q (energyCoordinates q u)
    change shifted q (energyCoordinates q u) (energyCoordinates q u) = 0 at hu
    rw [hu,Complex.zero_re] at hl
    have hn : ‖energyCoordinates q u‖ = 0 := by
      have hs : ‖energyCoordinates q u‖ ^ 2 = 0 :=
        (mul_eq_zero.mp
          (le_antisymm hl (mul_nonneg q.lower_pos.le (sq_nonneg _)))).resolve_left q.lower_pos.ne'
      exact (sq_eq_zero_iff).mp hs
    apply (energyCoordinates q).injective
    simpa only [map_zero] using norm_eq_zero.mp hn

instance energyNormedAddCommGroup : NormedAddCommGroup (EnergySpace q) := by
  letI : InnerProductSpace.Core ℂ (EnergySpace q) := energyCore q
  exact InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance energyInnerProductSpace : InnerProductSpace ℂ (EnergySpace q) := by
  letI : InnerProductSpace.Core ℂ (EnergySpace q) := energyCore q
  exact InnerProductSpace.ofCore (energyCore q).toCore

theorem energy_inner (u v : EnergySpace q) : ⟪u,v⟫_ℂ =
    shifted q (energyCoordinates q u) (energyCoordinates q v) := rfl

theorem energy_norm_sq (u : EnergySpace q) : ‖u‖ ^ 2 =
    (shifted q (energyCoordinates q u) (energyCoordinates q u)).re :=
  norm_sq_eq_re_inner (𝕜 := ℂ) u

/-- Coercivity bounds the energy norm above and below by the original norm. -/
theorem energy_norm_sq_bounds (u : EnergySpace q) :
    q.lower*‖energyCoordinates q u‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ q.upper*‖energyCoordinates q u‖ ^ 2 := by
  rw [energy_norm_sq]
  exact ⟨shifted_lower q _,shifted_upper q _⟩

theorem energy_original_bound (u : EnergySpace q) :
    ‖energyCoordinates q u‖ ≤ (Real.sqrt q.lower)⁻¹*‖u‖ := by
  have hs := Real.sq_sqrt q.lower_pos.le
  have hp := Real.sqrt_pos.mpr q.lower_pos
  have hl := (energy_norm_sq_bounds q u).1
  have he : Real.sqrt q.lower * ‖energyCoordinates q u‖ ≤ ‖u‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u)
    simpa only [← sq,mul_pow,Real.sq_sqrt q.lower_pos.le] using hl
  calc
    _ = (Real.sqrt q.lower)⁻¹*(Real.sqrt q.lower*‖energyCoordinates q u‖) := by field_simp [ne_of_gt hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp.le)

theorem energy_weighted_bound (u : Q) :
    ‖(energyCoordinates q).symm u‖ ≤ Real.sqrt q.upper * ‖u‖ := by
  have hu := q.lower_pos.le.trans q.lower_le_upper
  have hs := Real.sq_sqrt hu
  have hl := (energy_norm_sq_bounds q ((energyCoordinates q).symm u)).2
  rw [(energyCoordinates q).apply_symm_apply] at hl
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  simpa only [← sq,mul_pow,Real.sq_sqrt hu] using hl

/-- The energy norm and the original complete norm induce equivalent topologies. -/
def energyEquiv : EnergySpace q ≃L[ℂ] Q :=
  (energyCoordinates q).toContinuousLinearEquivOfBounds (Real.sqrt q.lower)⁻¹ (Real.sqrt q.upper)
    (energy_original_bound q) (energy_weighted_bound q)

variable [CompleteSpace Q]

instance energyCompleteSpace : CompleteSpace (EnergySpace q) := by
  let e : EnergySpace q ≃ᵤ Q :=
    { toEquiv := (energyEquiv q).toLinearEquiv.toEquiv
      uniformContinuous_toFun := (energyEquiv q).toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := (energyEquiv q).symm.toContinuousLinearMap.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

end MathPhys.CoerciveForm
