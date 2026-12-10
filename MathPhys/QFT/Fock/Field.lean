module

public import MathPhys.QFT.Fock.Operators

/-!
# Fields on the number-root domain

The initial field is `a†(f) + a(f)` on `D(N^(1/2))`. Its skew counterpart
`a†(f) - a(f)` is the operator entering momentum commutator forms.
Their symmetric and antisymmetric pairing identities, number estimates,
and real linear dependence on `f` are established on this exact domain.
No assertion that this initial field is already its self-adjoint closure is made.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

theorem creationOnRoot_add (f g : OneParticleSpace) :
    creationOnRoot (f + g) = creationOnRoot f + creationOnRoot g := by
  apply LinearMap.ext
  intro u
  apply lp.ext
  funext n
  cases n with
  | zero => simp
  | succ n => exact creationSector_add f g n _

theorem annihilationOnRoot_add (f g : OneParticleSpace) :
    annihilationOnRoot (f + g) = annihilationOnRoot f + annihilationOnRoot g := by
  apply LinearMap.ext
  intro u
  apply lp.ext
  funext n
  exact annihilationSector_add f g n _

theorem creationOnRoot_smul (c : ℂ) (f : OneParticleSpace) :
    creationOnRoot (c • f) = c • creationOnRoot f := by
  apply LinearMap.ext
  intro u
  apply lp.ext
  funext n
  cases n with
  | zero => simp
  | succ n => exact creationSector_smul c f n _

theorem annihilationOnRoot_smul (c : ℂ) (f : OneParticleSpace) :
    annihilationOnRoot (c • f) = (starRingEnd ℂ) c • annihilationOnRoot f := by
  apply LinearMap.ext
  intro u
  apply lp.ext
  funext n
  exact annihilationSector_smul c f n _

theorem creationOnRoot_sub (f g : OneParticleSpace) :
    creationOnRoot (f - g) = creationOnRoot f - creationOnRoot g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, creationOnRoot_add, creationOnRoot_smul]
  rw [neg_one_smul ℂ (creationOnRoot g), sub_eq_add_neg]

theorem annihilationOnRoot_sub (f g : OneParticleSpace) :
    annihilationOnRoot (f - g) = annihilationOnRoot f - annihilationOnRoot g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, annihilationOnRoot_add, annihilationOnRoot_smul]
  rw [map_neg, map_one, neg_one_smul ℂ (annihilationOnRoot g), sub_eq_add_neg]


/-- The initial symmetric field on the square-root number domain. -/
def field (f : OneParticleSpace) : Space →ₗ.[ℂ] Space where
  domain := (numberPower (1 / 2)).domain
  toFun := creationOnRoot f + annihilationOnRoot f

/-- The initial skew field on the square-root number domain. -/
def skewField (f : OneParticleSpace) : Space →ₗ.[ℂ] Space where
  domain := (numberPower (1 / 2)).domain
  toFun := creationOnRoot f - annihilationOnRoot f

@[simp] theorem field_apply (f : OneParticleSpace) (u : NumberRoot) :
    field f u = creationOnRoot f u + annihilationOnRoot f u := rfl

@[simp] theorem skewField_apply (f : OneParticleSpace) (u : NumberRoot) :
    skewField f u = creationOnRoot f u - annihilationOnRoot f u := rfl

theorem field_dense (f : OneParticleSpace) : Dense ((field f).domain : Set Space) :=
  numberRoot_dense

theorem annihilationOnRoot_pairing (f : OneParticleSpace) (u v : NumberRoot) :
    ⟪annihilationOnRoot f u, (v : Space)⟫_ℂ = ⟪(u : Space), creationOnRoot f v⟫_ℂ := by
  calc
    _ = (starRingEnd ℂ) ⟪(v : Space), annihilationOnRoot f u⟫_ℂ :=
      (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪creationOnRoot f v, (u : Space)⟫_ℂ :=
      congrArg (starRingEnd ℂ) (creationOnRoot_pairing f v u).symm
    _ = _ := inner_conj_symm _ _

/-- The initial field is symmetric on the common number-root domain. -/
theorem field_symmetric (f : OneParticleSpace) : (field f).IsFormalAdjoint (field f) := by
  change ∀ u v : NumberRoot,
    ⟪creationOnRoot f u + annihilationOnRoot f u, (v : Space)⟫_ℂ =
      ⟪(u : Space), creationOnRoot f v + annihilationOnRoot f v⟫_ℂ
  intro u v
  rw [inner_add_left, inner_add_right,
    creationOnRoot_pairing, annihilationOnRoot_pairing, add_comm]

/-- Pairing with the field is the Hermitian cross form of annihilation. -/
theorem field_pairing (f : OneParticleSpace) (u v : NumberRoot) :
    ⟪(u : Space), field f v⟫_ℂ =
      ⟪(u : Space), annihilationOnRoot f v⟫_ℂ +
        ⟪annihilationOnRoot f u, (v : Space)⟫_ℂ := by
  rw [field_apply, inner_add_right, annihilationOnRoot_pairing, add_comm]

/-- The skew field has the opposite adjoint pairing. -/
theorem skewField_pairing (f : OneParticleSpace) (u v : NumberRoot) :
    ⟪skewField f u, (v : Space)⟫_ℂ = -⟪(u : Space), skewField f v⟫_ℂ := by
  rw [skewField_apply, skewField_apply, inner_sub_left, inner_sub_right,
    creationOnRoot_pairing, annihilationOnRoot_pairing, neg_sub]

theorem numberRoot_norm_le_shifted (u : NumberRoot) :
    ‖numberPower (1 / 2) u‖ ≤ ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [shiftedRoot_norm_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The usual number bound for the initial field. -/
theorem field_norm_le (f : OneParticleSpace) (u : NumberRoot) :
    ‖field f u‖ ≤ 2 * ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ := by
  rw [field_apply]
  calc
    _ ≤ ‖creationOnRoot f u‖ + ‖annihilationOnRoot f u‖ := norm_add_le _ _
    _ ≤ ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ +
        ‖f‖ * ‖numberPower (1 / 2) u‖ :=
      add_le_add (creationOnRoot_norm_le f u) (annihilationOnRoot_norm_le f u)
    _ ≤ ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ +
        ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (numberRoot_norm_le_shifted u) (norm_nonneg f))
    _ = _ := by ring

/-- The same number bound holds for the skew field. -/
theorem skewField_norm_le (f : OneParticleSpace) (u : NumberRoot) :
    ‖skewField f u‖ ≤ 2 * ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ := by
  rw [skewField_apply]
  calc
    _ ≤ ‖creationOnRoot f u‖ + ‖annihilationOnRoot f u‖ := norm_sub_le _ _
    _ ≤ ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ +
        ‖f‖ * ‖numberPower (1 / 2) u‖ :=
      add_le_add (creationOnRoot_norm_le f u) (annihilationOnRoot_norm_le f u)
    _ ≤ ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ +
        ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (numberRoot_norm_le_shifted u) (norm_nonneg f))
    _ = _ := by ring

theorem field_add (f g : OneParticleSpace) (u : NumberRoot) :
    field (f + g) u = field f u + field g u := by
  simp only [field_apply, creationOnRoot_add, annihilationOnRoot_add, LinearMap.add_apply]
  abel

theorem skewField_add (f g : OneParticleSpace) (u : NumberRoot) :
    skewField (f + g) u = skewField f u + skewField g u := by
  simp only [skewField_apply, creationOnRoot_add, annihilationOnRoot_add, LinearMap.add_apply]
  abel

theorem field_real_smul (r : ℝ) (f : OneParticleSpace) (u : NumberRoot) :
    field ((r : ℂ) • f) u = (r : ℂ) • field f u := by
  simp only [field_apply, creationOnRoot_smul, annihilationOnRoot_smul, Complex.conj_ofReal,
    LinearMap.smul_apply, smul_add]

theorem skewField_real_smul (r : ℝ) (f : OneParticleSpace) (u : NumberRoot) :
    skewField ((r : ℂ) • f) u = (r : ℂ) • skewField f u := by
  simp only [skewField_apply, creationOnRoot_smul, annihilationOnRoot_smul, Complex.conj_ofReal,
    LinearMap.smul_apply, smul_sub]

end Fock
