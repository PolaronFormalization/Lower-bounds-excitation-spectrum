module

public import MathPhys.QFT.Fock.ExponentialSector
public import MathPhys.QFT.Fock.ExponentialTotality
public import MathPhys.QFT.Fock.Field

/-!
# Coherent eigenvectors and field pairings

Annihilation acts on every exponential vector in its maximal domain
with eigenvalue `⟪f,g⟫`. On the common number-root domain the same
identity follows sectorwise. Totality also characterizes Fock vectors
by their pairings against exponential vectors.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

/-- Annihilation of an exponential vector, for any proof of number-root membership. -/
theorem annihilationOnRoot_exponential (f g : OneParticleSpace)
    (u : NumberRoot) (hu : (u : Space) = exponential g) :
    annihilationOnRoot f u = ⟪f,g⟫_ℂ • exponential g := by
  apply lp.ext
  funext n
  rw [annihilationOnRoot_apply,hu]
  exact annihilationSector_exponential n f g

/-- Exponential vectors belong to the maximal annihilation domain without a domain choice. -/
theorem exponential_mem_annihilation (f g : OneParticleSpace) :
    exponential g ∈ (annihilation f).domain := by
  rw [annihilation_domain_iff]
  have hs := (lp.memℓp_two_iff_sq _).mp (⟪f,g⟫_ℂ • exponential g).property
  convert hs using 1
  funext n
  rw [exponential_apply,annihilationSector_exponential]
  rfl

/-- The maximal annihilation action has the same coherent eigenvalue. -/
theorem annihilation_exponential (f g : OneParticleSpace) :
    annihilation f ⟨exponential g,exponential_mem_annihilation f g⟩ =
      ⟪f,g⟫_ℂ • exponential g := by
  apply lp.ext
  funext n
  exact annihilationSector_exponential n f g

/-- Pairings against exponential vectors determine an arbitrary Fock vector. -/
theorem exponential_inner_ext {u v : Space}
    (h : ∀ g, ⟪u,exponential g⟫_ℂ = ⟪v,exponential g⟫_ℂ) : u = v := by
  apply sub_eq_zero.mp
  apply weightedExponential_orthogonal_zero (fun _ => 1) exponential
    (fun g n => by simp [exponential_apply]) (fun _ => one_ne_zero) ⊤ (by simp) (u-v)
  intro g _
  rw [inner_sub_left,h,sub_self]

end Fock
