module

public import MathPhys.QFT.Fock.Weyl
public import MathPhys.QFT.Fock.ExponentialField

/-!
# Weyl covariance on coherent vectors

Creation covariance follows from the actual adjoint pairing against
exponential vectors. Annihilation covariance follows directly sectorwise.
No differentiability or formal Weyl axioms are used. Domain inputs are
explicit, allowing the identities to be used with any canonical graph coordinates.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

/-- Creation paired against an exponential vector has its literal coherent eigenvalue. -/
theorem creationOnRoot_exponential_inner (f : OneParticleSpace) (u : NumberRoot)
    (g : OneParticleSpace) :
    ⟪creationOnRoot f u,exponential g⟫_ℂ = ⟪(u : Space),⟪f,g⟫_ℂ • exponential g⟫_ℂ := by
  have h := creation_annihilation_pairing f ⟨u,creation_mem_root f u⟩
    ⟨exponential g,exponential_mem_annihilation f g⟩
  rw [annihilation_exponential] at h
  exact h

/-- Creation covariance on an exponential vector, with arbitrary proofs of domain membership. -/
theorem weyl_creation_exponential (f h g : OneParticleSpace)
    (u v : NumberRoot) (hu : (u : Space) = exponential g)
    (hv : (v : Space) = weyl f (exponential g)) :
    creationOnRoot h v = weyl f (creationOnRoot h u + ⟪f,h⟫_ℂ • exponential g) := by
  apply (weyl f).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply exponential_inner_ext
  intro k
  have he : ⟪(weyl f).symm (creationOnRoot h v),exponential k⟫_ℂ =
      ⟪creationOnRoot h v,weyl f (exponential k)⟫_ℂ := by
    rw [← (weyl f).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  calc
    _ = ⟪h,k+f⟫_ℂ * ⟪weyl f (exponential g),weyl f (exponential k)⟫_ℂ := by
      rw [weyl_exponential f k,inner_smul_right,creationOnRoot_exponential_inner,
        inner_smul_right,hv]
      simp only [inner_smul_right]
      ring
    _ = ⟪h,k+f⟫_ℂ * ⟪exponential g,exponential k⟫_ℂ := by
      rw [(weyl f).inner_map_map]
    _ = _ := by
      rw [inner_add_left,creationOnRoot_exponential_inner,hu,inner_smul_right,
        inner_smul_left,inner_conj_symm,inner_add_right]
      ring

/-- Annihilation covariance on an exponential vector with an arbitrary number-root input. -/
theorem weyl_annihilation_exponential (f h g : OneParticleSpace)
    (u : NumberRoot) (hu : (u : Space) = weyl f (exponential g)) :
    annihilationOnRoot h u = weyl f ((⟪h,g⟫_ℂ + ⟪h,f⟫_ℂ) • exponential g) := by
  apply lp.ext
  funext n
  rw [annihilationOnRoot_apply,hu,weyl_exponential,map_smul,weyl_exponential]
  change annihilationSector h n (Weyl.coefficient f g • exponentialSector (g+f) (n+1)) =
    (⟪h,g⟫_ℂ + ⟪h,f⟫_ℂ) • (Weyl.coefficient f g • exponentialSector (g+f) n)
  rw [map_smul,annihilationSector_exponential,inner_add_right,smul_comm]

end Fock
