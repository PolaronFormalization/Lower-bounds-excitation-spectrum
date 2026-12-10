module

public import MathPhys.QFT.Fock.MomentumForm
public import MathPhys.QFT.Fock.Field

/-!
# Dependence of energy forms on their coefficients

Field and momentum commutator forms are additive in their one-particle
coefficients. The difference identities relate cutoff approximations to
the ultraviolet tail on the same energy space.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

theorem creationMap_add (f g : OneParticleSpace) :
    d.creationMap (f + g) = d.creationMap f + d.creationMap g := by
  ext u
  simp only [creationMap_apply, creationOnRoot_add, LinearMap.add_apply,
    add_apply]

theorem annihilationMap_add (f g : OneParticleSpace) :
    d.annihilationMap (f + g) = d.annihilationMap f + d.annihilationMap g := by
  ext u
  simp only [annihilationMap_apply, annihilationOnRoot_add, LinearMap.add_apply,
    add_apply]

theorem creationMap_sub (f g : OneParticleSpace) :
    d.creationMap (f - g) = d.creationMap f - d.creationMap g := by
  ext u
  simp only [creationMap_apply, creationOnRoot_sub, LinearMap.sub_apply,
    sub_apply]

theorem annihilationMap_sub (f g : OneParticleSpace) :
    d.annihilationMap (f - g) = d.annihilationMap f - d.annihilationMap g := by
  ext u
  simp only [annihilationMap_apply, annihilationOnRoot_sub, LinearMap.sub_apply,
    sub_apply]

@[simp] theorem creationMap_zero : d.creationMap 0 = 0 := by
  have h := d.creationMap_sub (0 : OneParticleSpace) 0
  simpa only [sub_self] using h

@[simp] theorem annihilationMap_zero : d.annihilationMap 0 = 0 := by
  have h := d.annihilationMap_sub (0 : OneParticleSpace) 0
  simpa only [sub_self] using h

theorem skewMap_sub (f g : OneParticleSpace) :
    d.skewMap (f - g) = d.skewMap f - d.skewMap g := by
  rw [skewMap, creationMap_sub, annihilationMap_sub, skewMap, skewMap]
  abel

@[simp] theorem skewMap_zero : d.skewMap 0 = 0 := by
  simp only [skewMap, creationMap_zero, annihilationMap_zero, sub_self]

theorem fieldForm_add (f g : OneParticleSpace) :
    d.fieldForm (f + g) = d.fieldForm f + d.fieldForm g := by
  ext u v
  simp only [fieldForm, MathPhys.Form.cross_apply, annihilationMap_add,
    add_apply, ContinuousLinearMap.coe_coe, LinearMap.add_apply,
    inner_add_left, inner_add_right]
  ring

theorem fieldForm_sub (f g : OneParticleSpace) :
    d.fieldForm (f - g) = d.fieldForm f - d.fieldForm g := by
  ext u v
  simp only [fieldForm, MathPhys.Form.cross_apply, annihilationMap_sub,
    sub_apply, ContinuousLinearMap.coe_coe, LinearMap.sub_apply,
    inner_sub_left, inner_sub_right]
  ring

@[simp] theorem fieldForm_zero : d.fieldForm 0 = 0 := by
  have h := d.fieldForm_sub (0 : OneParticleSpace) 0
  simpa only [sub_self] using h

/-- Additivity packages finite coefficient sums without additional analytic assumptions. -/
def fieldFormAddHom : OneParticleSpace →+ MathPhys.Form Q where
  toFun := d.fieldForm
  map_zero' := d.fieldForm_zero
  map_add' := d.fieldForm_add

theorem fieldForm_sum {κ : Type*} (s : Finset κ) (f : κ → OneParticleSpace) :
    d.fieldForm (∑ j ∈ s, f j) = ∑ j ∈ s, d.fieldForm (f j) :=
  map_sum d.fieldFormAddHom f s

theorem momentumForm_sub (f g : ι → OneParticleSpace) :
    d.momentumForm (fun j => f j - g j) = d.momentumForm f - d.momentumForm g := by
  ext u v
  simp only [momentumForm, MathPhys.Form.crossSum_apply, skewMap_sub,
    sub_apply, ContinuousLinearMap.coe_coe, LinearMap.sub_apply,
    inner_sub_left, inner_sub_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp] theorem momentumForm_zero : d.momentumForm (fun _ => 0) = 0 := by
  have h := d.momentumForm_sub (fun _ => (0 : OneParticleSpace)) (fun _ => 0)
  simpa only [sub_self] using h

end Fock.KineticEnergy
