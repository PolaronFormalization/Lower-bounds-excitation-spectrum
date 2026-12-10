module

public import MathPhys.QFT.Fock.WeylCoherent
public import MathPhys.QFT.Fock.ExponentialNumber
public import MathPhys.QFT.Fock.NumberGraph

/-!
# Weyl number identity on exponential vectors

The number action on an exponential vector is its creation action with
the same one-particle coefficient. Together with creation and annihilation
covariance this proves `N W(f)=W(f)(N+φ(f)+‖f‖²)` on actual exponential
vectors, with their maximal operator-domain membership proved first.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

theorem number_exponential (g : OneParticleSpace) (u : number.domain)
    (hu : (u : Space) = exponential g) :
    number u = creationOnRoot g (exponentialRoot g) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [number_apply, Nat.cast_zero, zero_smul, creationOnRoot_zero]
  | succ n =>
    rw [number_apply, hu, exponential_apply, creationOnRoot_succ, exponentialRoot_coe,
      exponential_apply, creationSector_exponential]
    simp only [Nat.cast_add, Nat.cast_one]

theorem weyl_exponential_mem_number (f g : OneParticleSpace) :
    weyl f (exponential g) ∈ number.domain := by
  rw [weyl_exponential]
  exact Submodule.smul_mem _ _ (exponential_mem_number _)

def weylExponentialNumber (f g : OneParticleSpace) : number.domain :=
  ⟨weyl f (exponential g), weyl_exponential_mem_number f g⟩

@[simp] theorem weylExponentialNumber_coe (f g : OneParticleSpace) :
    (weylExponentialNumber f g : Space) = weyl f (exponential g) := rfl

theorem number_weyl_exponential (f g : OneParticleSpace) :
    number (weylExponentialNumber f g) =
      creationOnRoot (g + f) (numberRootInput (weylExponentialNumber f g)) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [number_apply, Nat.cast_zero, zero_smul, creationOnRoot_zero]
  | succ n =>
    rw [number_apply, creationOnRoot_succ, numberRootInput_coe, weylExponentialNumber_coe,
      weyl_exponential]
    simp only [lp.coeFn_smul, Pi.smul_apply, exponential_apply, map_smul,
      creationSector_exponential, Nat.cast_add, Nat.cast_one]
    exact smul_comm (n + 1 : ℂ) (Weyl.coefficient f g) (exponentialSector (g + f) (n + 1))

/-- The exact number conjugation identity before extension from the exponential core. -/
theorem weyl_number_exponential (f g : OneParticleSpace) :
    number (weylExponentialNumber f g) = weyl f
      (number ⟨exponential g, exponential_mem_number g⟩ +
        field f (exponentialRoot g) + ((‖f‖ ^ 2 : ℝ) : ℂ) • exponential g) := by
  rw [number_weyl_exponential,
    weyl_creation_exponential f (g + f) g (exponentialRoot g)
      (numberRootInput (weylExponentialNumber f g)) rfl
      ((numberRootInput_coe _).trans (weylExponentialNumber_coe f g))]
  congr 1
  rw [creationOnRoot_add, LinearMap.add_apply, inner_add_right, add_smul,
    number_exponential g _ rfl, field_apply,
    annihilationOnRoot_exponential f g (exponentialRoot g) rfl,
    inner_self_eq_norm_sq_to_K]
  push_cast
  abel

end Fock
