module

public import MathPhys.QFT.Fock.Creation
public import MathPhys.QFT.Fock.NumberRoot

/-!
# Creation and annihilation on Fock space

The sector maps assemble into maximal operators: their domains consist of
vectors whose created or annihilated sectors are square summable. Both
operators are defined on `D(N^(1/2))`. There, their usual number estimates
are proved with the exact constants `‖f‖`; the boundedness is relative to
the square-root number norm, not the ambient norm on the domain subtype.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

/-- Creation on its maximal square-summable output domain. -/
def creation (f : OneParticleSpace) : Space →ₗ.[ℂ] Space := lp.raise (creationSector f)

/-- Annihilation on its maximal square-summable output domain. -/
def annihilation (f : OneParticleSpace) : Space →ₗ.[ℂ] Space := lp.lower (annihilationSector f)

theorem creation_domain_iff (f : OneParticleSpace) (u : Space) :
    u ∈ (creation f).domain ↔ Summable (fun n => ‖creationSector f n (u n)‖ ^ 2) :=
  lp.raise_domain_iff _ _

theorem annihilation_domain_iff (f : OneParticleSpace) (u : Space) :
    u ∈ (annihilation f).domain ↔
      Summable (fun n => ‖annihilationSector f n (u (n + 1))‖ ^ 2) :=
  lp.lower_domain_iff _ _

@[simp] theorem creation_zero (f : OneParticleSpace) (u : (creation f).domain) :
    creation f u 0 = 0 := rfl

@[simp] theorem creation_succ (f : OneParticleSpace) (u : (creation f).domain) (n : ℕ) :
    creation f u (n + 1) = creationSector f n ((u : Space) n) := rfl

@[simp] theorem annihilation_apply (f : OneParticleSpace)
    (u : (annihilation f).domain) (n : ℕ) :
    annihilation f u n = annihilationSector f n ((u : Space) (n + 1)) := rfl

theorem creation_dense (f : OneParticleSpace) : Dense ((creation f).domain : Set Space) :=
  lp.raise_dense _

theorem annihilation_dense (f : OneParticleSpace) : Dense ((annihilation f).domain : Set Space) :=
  lp.lower_dense _

/-- The maximal creation and annihilation operators are formal adjoints. -/
theorem creation_annihilation_pairing (f : OneParticleSpace)
    (u : (creation f).domain) (v : (annihilation f).domain) :
    ⟪creation f u, (v : Space)⟫_ℂ = ⟪(u : Space), annihilation f v⟫_ℂ :=
  lp.raise_lower_pairing _ _ (creationSector_pairing f) u v

theorem creationSector_root_bound (f : OneParticleSpace)
    (u : (shiftedNumberPower (1 / 2)).domain) (n : ℕ) :
    ‖creationSector f n ((u : Space) n)‖ ≤
      ‖f‖ * ‖shiftedNumberPower (1 / 2) u n‖ := by
  rw [shiftedRoot_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (Real.sqrt (n + 1 : ℕ) * ‖f‖) * ‖(u : Space) n‖ := creationSector_bound f n _
    _ = _ := by ring

theorem annihilationSector_root_bound (f : OneParticleSpace) (u : NumberRoot) (n : ℕ) :
    ‖annihilationSector f n ((u : Space) (n + 1))‖ ≤
      ‖f‖ * ‖numberPower (1 / 2) u (n + 1)‖ := by
  rw [numberRoot_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ ‖annihilationSector f n‖ * ‖(u : Space) (n + 1)‖ :=
      (annihilationSector f n).le_opNorm _
    _ ≤ (Real.sqrt (n + 1 : ℕ) * ‖f‖) * ‖(u : Space) (n + 1)‖ :=
      mul_le_mul_of_nonneg_right (annihilationSector_norm_le f n) (norm_nonneg _)
    _ = _ := by ring

theorem creation_mem_shiftedRoot (f : OneParticleSpace)
    (u : (shiftedNumberPower (1 / 2)).domain) : (u : Space) ∈ (creation f).domain := by
  let w := shiftedNumberPower (1 / 2) u
  have hs := (lp.memℓp_two_iff_sq _).mp w.property
  apply (creation_domain_iff f _).mpr
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hs.mul_left (‖f‖ ^ 2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (creationSector_root_bound f u n) 2

theorem creation_mem_root (f : OneParticleSpace) (u : NumberRoot) :
    (u : Space) ∈ (creation f).domain :=
  creation_mem_shiftedRoot f (shiftedRootInput u)

theorem annihilation_mem_root (f : OneParticleSpace) (u : NumberRoot) :
    (u : Space) ∈ (annihilation f).domain := by
  let w := numberPower (1 / 2) u
  have hs := (lp.memℓp_two_iff_sq _).mp w.property
  have hs' : Summable (fun n => ‖w (n + 1)‖ ^ 2) := (summable_nat_add_iff 1).mpr hs
  apply (annihilation_domain_iff f _).mpr
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hs'.mul_left (‖f‖ ^ 2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (annihilationSector_root_bound f u n) 2

/-- Creation restricted to the common number-root domain. -/
def creationOnRoot (f : OneParticleSpace) : NumberRoot →ₗ[ℂ] Space :=
  (creation f).toFun.comp (Submodule.inclusion fun u hu => creation_mem_root f ⟨u, hu⟩)

/-- Annihilation restricted to the common number-root domain. -/
def annihilationOnRoot (f : OneParticleSpace) : NumberRoot →ₗ[ℂ] Space :=
  (annihilation f).toFun.comp
    (Submodule.inclusion fun u hu => annihilation_mem_root f ⟨u, hu⟩)

@[simp] theorem creationOnRoot_zero (f : OneParticleSpace) (u : NumberRoot) :
    creationOnRoot f u 0 = 0 := rfl

@[simp] theorem creationOnRoot_succ (f : OneParticleSpace) (u : NumberRoot) (n : ℕ) :
    creationOnRoot f u (n + 1) = creationSector f n ((u : Space) n) := rfl

@[simp] theorem annihilationOnRoot_apply (f : OneParticleSpace) (u : NumberRoot) (n : ℕ) :
    annihilationOnRoot f u n = annihilationSector f n ((u : Space) (n + 1)) := rfl

/-- The creation estimate on the exact number-root domain. -/
theorem creationOnRoot_norm_le (f : OneParticleSpace) (u : NumberRoot) :
    ‖creationOnRoot f u‖ ≤ ‖f‖ * ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ := by
  let v := creationOnRoot f u
  let w := shiftedNumberPower (1 / 2) (shiftedRootInput u)
  change ‖v‖ ≤ ‖f‖ * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (norm_nonneg f) (norm_nonneg w))).mp
  have hv := (lp.memℓp_two_iff_sq _).mp v.property
  have hv' : Summable (fun n => ‖v (n + 1)‖ ^ 2) := (summable_nat_add_iff 1).mpr hv
  have hw := (lp.memℓp_two_iff_sq _).mp w.property
  rw [Fock.norm_sq_eq_tsum, mul_pow, Fock.norm_sq_eq_tsum, hv.tsum_eq_zero_add,
    show v 0 = 0 from creationOnRoot_zero f u, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hv' (hw.mul_left _)
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (creationSector_root_bound f (shiftedRootInput u) n) 2

/-- The annihilation estimate on the exact number-root domain. -/
theorem annihilationOnRoot_norm_le (f : OneParticleSpace) (u : NumberRoot) :
    ‖annihilationOnRoot f u‖ ≤ ‖f‖ * ‖numberPower (1 / 2) u‖ := by
  let v := annihilationOnRoot f u
  let w := numberPower (1 / 2) u
  change ‖v‖ ≤ ‖f‖ * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (norm_nonneg f) (norm_nonneg w))).mp
  have hv := (lp.memℓp_two_iff_sq _).mp v.property
  have hw := (lp.memℓp_two_iff_sq _).mp w.property
  have hw' : Summable (fun n => ‖w (n + 1)‖ ^ 2) := (summable_nat_add_iff 1).mpr hw
  have hw₀ : w 0 = 0 := by simp [w]
  rw [Fock.norm_sq_eq_tsum, mul_pow, Fock.norm_sq_eq_tsum, hw.tsum_eq_zero_add,
    hw₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hv (hw'.mul_left _)
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (annihilationSector_root_bound f u n) 2

theorem creationOnRoot_pairing (f : OneParticleSpace) (u v : NumberRoot) :
    ⟪creationOnRoot f u, (v : Space)⟫_ℂ = ⟪(u : Space), annihilationOnRoot f v⟫_ℂ :=
  creation_annihilation_pairing f ⟨u, creation_mem_root f u⟩ ⟨v, annihilation_mem_root f v⟩


end Fock
