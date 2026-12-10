module

public import MathPhys.QFT.Fock.TensorSplit

/-!
# Uniform realization of the bosonic sectors

Every sector is unitarily identified with the symmetric ambient L²
subspace. At particle number zero this is the constant empty-product
realization of the scalar vacuum; at positive particle number it is the
identity. This permits uniform maximal multiplication operators.
-/

@[expose] public section

noncomputable section

namespace Fock

/-- The uniform isometric inclusion into the actual symmetric subspace. -/
def sectorRealizationMap (n : ℕ) : Sector n →ₗᵢ[ℂ] symmetricSector n where
  toLinearMap := (sectorEmbedding n).toLinearMap.codRestrict (symmetricSector n).toSubmodule
    (sectorEmbedding_mem n)
  norm_map' u := (sectorEmbedding n).norm_map u

theorem sectorRealizationMap_surjective (n : ℕ) : Function.Surjective (sectorRealizationMap n) := by
  cases n with
  | zero =>
    intro u
    obtain ⟨c,hc⟩ := vacuumEmbedding_surjective (u : AmbientSector 0)
    exact ⟨c,Subtype.ext hc⟩
  | succ n => exact fun u => ⟨u,rfl⟩

/-- Every bosonic sector, including the vacuum, is the symmetric L² subspace. -/
def sectorRealization (n : ℕ) : Sector n ≃ₗᵢ[ℂ] symmetricSector n :=
  LinearIsometryEquiv.ofSurjective (sectorRealizationMap n) (sectorRealizationMap_surjective n)

@[simp] theorem sectorRealization_coe (n : ℕ) (u : Sector n) :
    (sectorRealization n u : AmbientSector n) = sectorEmbedding n u := rfl

end Fock
