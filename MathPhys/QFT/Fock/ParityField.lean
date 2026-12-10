module

public import MathPhys.QFT.Fock.ParityNumber
public import MathPhys.QFT.Fock.Field
public import MathPhys.QFT.Fock.EnergyField

/-!
# Parity covariance of creation and annihilation

Creation and annihilation change the particle number by one. Parity
therefore anticommutes with both on their exact maximal domains and on
the common number-root domain. The ordinary field changes sign, while
the number energy is preserved.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem parity_mem_creation_domain_iff (f : OneParticleSpace) (u : Space) :
    parity u ∈ (creation f).domain ↔ u ∈ (creation f).domain := by
  rw [creation_domain_iff, creation_domain_iff]
  simp only [parity_apply, map_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem parity_mem_annihilation_domain_iff (f : OneParticleSpace) (u : Space) :
    parity u ∈ (annihilation f).domain ↔ u ∈ (annihilation f).domain := by
  rw [annihilation_domain_iff, annihilation_domain_iff]
  simp only [parity_apply, map_smul, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Parity preserves the exact creation domain. -/
def creationParity (f : OneParticleSpace) : (creation f).domain →ₗ[ℂ] (creation f).domain where
  toFun u := ⟨parity (u : Space), (parity_mem_creation_domain_iff f u).mpr u.property⟩
  map_add' u v := Subtype.ext (parity.map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext (parity.map_smul c (u : Space))

/-- Parity preserves the exact annihilation domain. -/
def annihilationParity (f : OneParticleSpace) :
    (annihilation f).domain →ₗ[ℂ] (annihilation f).domain where
  toFun u := ⟨parity (u : Space), (parity_mem_annihilation_domain_iff f u).mpr u.property⟩
  map_add' u v := Subtype.ext (parity.map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext (parity.map_smul c (u : Space))

@[simp] theorem creationParity_coe (f : OneParticleSpace) (u : (creation f).domain) :
    (creationParity f u : Space) = parity (u : Space) := rfl

@[simp] theorem annihilationParity_coe (f : OneParticleSpace) (u : (annihilation f).domain) :
    (annihilationParity f u : Space) = parity (u : Space) := rfl

theorem parity_creation_maximal (f : OneParticleSpace) (u : (creation f).domain) :
    parity (creation f u) = -creation f (creationParity f u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [parity_apply, creation_zero, smul_zero, lp.coeFn_neg, Pi.neg_apply, neg_zero]
  | succ n =>
    simp only [parity_apply, creation_succ, lp.coeFn_neg, Pi.neg_apply]
    rw [creationParity_coe, parity_apply, map_smul, pow_succ, mul_smul, neg_one_smul, smul_neg]

theorem parity_annihilation_maximal (f : OneParticleSpace) (u : (annihilation f).domain) :
    parity (annihilation f u) = -annihilation f (annihilationParity f u) := by
  apply lp.ext
  funext n
  simp only [parity_apply, annihilation_apply, lp.coeFn_neg, Pi.neg_apply]
  rw [annihilationParity_coe, parity_apply, map_smul, pow_succ, mul_smul, neg_one_smul,
    smul_neg, neg_neg]

theorem parity_creation (f : OneParticleSpace) (u : NumberRoot) :
    parity (creationOnRoot f u) = -creationOnRoot f (parityRoot u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [parity_apply, creationOnRoot_zero, smul_zero, lp.coeFn_neg, Pi.neg_apply, neg_zero]
  | succ n =>
    simp only [parity_apply, creationOnRoot_succ, lp.coeFn_neg, Pi.neg_apply]
    rw [parityRoot_coe, parity_apply, map_smul, pow_succ, mul_smul, neg_one_smul, smul_neg]

theorem parity_annihilation (f : OneParticleSpace) (u : NumberRoot) :
    parity (annihilationOnRoot f u) = -annihilationOnRoot f (parityRoot u) := by
  apply lp.ext
  funext n
  simp only [parity_apply, annihilationOnRoot_apply, lp.coeFn_neg, Pi.neg_apply]
  rw [parityRoot_coe, parity_apply, map_smul, pow_succ, mul_smul, neg_one_smul, smul_neg, neg_neg]

theorem parity_field (f : OneParticleSpace) (u : NumberRoot) :
    parity (field f u) = -field f (parityRoot u) := by
  rw [field_apply, field_apply, map_add, parity_creation, parity_annihilation, neg_add]

theorem parity_skewField (f : OneParticleSpace) (u : NumberRoot) :
    parity (skewField f u) = -skewField f (parityRoot u) := by
  rw [skewField_apply, skewField_apply, map_sub, parity_creation, parity_annihilation]
  abel

theorem numberCreation_parity (f : OneParticleSpace) (u : Space) :
    parity (numberEnergy.creationMap f u) = -numberEnergy.creationMap f (parity u) := by
  change parity (creationOnRoot f (numberInput u)) = -creationOnRoot f (numberInput (parity u))
  rw [parity_creation, numberInput_parity]

theorem numberAnnihilation_parity (f : OneParticleSpace) (u : Space) :
    parity (numberEnergy.annihilationMap f u) = -numberEnergy.annihilationMap f (parity u) := by
  change parity (annihilationOnRoot f (numberInput u)) = -annihilationOnRoot f (numberInput (parity u))
  rw [parity_annihilation, numberInput_parity]

end Fock
