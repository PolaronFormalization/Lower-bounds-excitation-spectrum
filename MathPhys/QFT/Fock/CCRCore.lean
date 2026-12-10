module

public import MathPhys.QFT.Fock.WeylField
public import MathPhys.QFT.Fock.FieldNumberBounds

/-!
# The canonical commutator on coherent test vectors

The mixed creation-annihilation pairing defect is invariant under actual
Weyl displacement. Its value against the vacuum is zero by the concrete
one-particle sector formula. Displacing that vacuum proves the identity
against every exponential vector, with no commutation relation assumed.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

theorem exponential_zero : exponential 0 = vacuum := by
  apply lp.ext
  funext n
  cases n with
  | zero => rw [exponential_vacuum, vacuum_zero]
  | succ n =>
    rw [exponential_apply, exponentialSector, vacuum_succ]
    have ht : tensorPower (n + 1) 0 = 0 := norm_eq_zero.mp (by
      rw [tensorPower_norm, norm_zero, zero_pow (Nat.succ_ne_zero n)])
    rw [ht, smul_zero]

namespace CCR

def vacuumNumber : number.domain := ⟨vacuum, vacuum_mem_number_domain⟩

def vacuumInput : NumberRoot := numberRootInput vacuumNumber

@[simp] theorem vacuumInput_coe : (vacuumInput : Space) = vacuum := numberRootInput_coe _

theorem annihilation_vacuum (f : OneParticleSpace) : annihilationOnRoot f vacuumInput = 0 := by
  apply lp.ext
  funext n
  rw [annihilationOnRoot_apply, vacuumInput_coe, vacuum_succ, map_zero]
  rfl

theorem annihilation_creation_vacuum (f g : OneParticleSpace) :
    annihilationOnRoot f (creationNumberRoot g vacuumNumber) = ⟪f, g⟫_ℂ • vacuum := by
  apply lp.ext
  funext n
  rw [annihilationOnRoot_apply, creationNumberRoot_coe, creationOnRoot_succ, numberRootInput_coe]
  change annihilationSector f n (creationSector g n (vacuum n)) = ⟪f, g⟫_ℂ • vacuum n
  cases n with
  | zero =>
    rw [vacuum_zero]
    have hc := creationSector_tensorPower 0 g
    change creationSector g 0 (1 : ℂ) = (Real.sqrt (1 : ℕ) : ℂ) • tensorPower 1 g at hc
    norm_num only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_smul] at hc
    rw [hc]
    have hunit (c : ℂ) : c • (show Sector 0 from (1 : ℂ)) = c := by
      change c * (1 : ℂ) = c
      exact mul_one c
    rw [hunit]
    have ha := annihilationSector_tensorPower 0 f g
    change annihilationSector f 0 (tensorPower 1 g) =
      ((Real.sqrt (1 : ℕ) : ℂ) * ⟪f, g⟫_ℂ) • (1 : ℂ) at ha
    simpa only [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      smul_eq_mul, mul_one] using ha
  | succ n => rw [vacuum_succ, map_zero, map_zero, smul_zero]

/-- The weak mixed commutator, before proving that it vanishes. -/
def defect (f g : OneParticleSpace) (u v : NumberRoot) : ℂ :=
  ⟪creationOnRoot f u, creationOnRoot g v⟫_ℂ -
    ⟪annihilationOnRoot g u, annihilationOnRoot f v⟫_ℂ - ⟪f, g⟫_ℂ * ⟪(u : Space), (v : Space)⟫_ℂ

theorem defect_smul_right (f g : OneParticleSpace) (u v : NumberRoot) (c : ℂ) :
    defect f g u (c • v) = c * defect f g u v := by
  simp only [defect, map_smul, Submodule.coe_smul, inner_smul_right]
  ring

theorem defect_weyl (f g h : OneParticleSpace) (u v : NumberRoot) :
    defect f g (weylRootInput h u) (weylRootInput h v) = defect f g u v := by
  simp only [defect, weyl_creation, weyl_annihilation, weylRootInput_coe,
    LinearIsometryEquiv.inner_map_map, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_conj_symm,
    creationOnRoot_pairing, annihilationOnRoot_pairing]
  ring

theorem defect_vacuum (f g : OneParticleSpace) (u : NumberRoot) :
    defect f g u vacuumInput = 0 := by
  have h := creationOnRoot_pairing f u (creationNumberRoot g vacuumNumber)
  rw [creationNumberRoot_coe, annihilation_creation_vacuum, inner_smul_right] at h
  change ⟪creationOnRoot f u, creationOnRoot g vacuumInput⟫_ℂ =
    ⟪f, g⟫_ℂ * ⟪(u : Space), vacuum⟫_ℂ at h
  rw [defect, h, annihilation_vacuum, inner_zero_right, vacuumInput_coe]
  ring

theorem defect_exponential (f g h : OneParticleSpace) (u : NumberRoot) :
    defect f g u (exponentialRoot h) = 0 := by
  have hu : weylRootInput h (weylRootInput (-h) u) = u := by
    apply Subtype.ext
    simp only [weylRootInput_coe]
    rw [← weyl_symm, LinearIsometryEquiv.apply_symm_apply]
  have hv : weylRootInput h vacuumInput = Weyl.coefficient h 0 • exponentialRoot h := by
    apply Subtype.ext
    rw [weylRootInput_coe, vacuumInput_coe, ← exponential_zero, weyl_exponential]
    simp only [zero_add, Submodule.coe_smul, exponentialRoot_coe]
  have he := defect_weyl f g h (weylRootInput (-h) u) vacuumInput
  rw [hu, hv, defect_smul_right, defect_vacuum] at he
  exact (mul_eq_zero.mp he).resolve_left (by unfold Weyl.coefficient; exact Complex.exp_ne_zero _)

end CCR
end Fock
