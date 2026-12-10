module

public import StrongCoupling.Fock.Unitary
public import MathPhys.QFT.Fock.Field
public import MathPhys.Analysis.Fourier.Physical

/-!
# Covariance of fields and Weyl operators

Annihilation is computed on diagonal tensor powers and creation follows
by adjointness. This also controls the maximal domains, even outside the
square-root number domain. The last definition fixes the Fourier convention.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Fock

variable (U : OneParticleSpace ≃ₗᵢ[ℂ] OneParticleSpace) (f : OneParticleSpace)

theorem sectorUnitary_annihilation (n : ℕ) (u : Sector (n + 1)) :
    sectorUnitary U n (annihilationSector f n u) =
      annihilationSector (U f) n (sectorUnitary U (n + 1) u) := by
  have h : (sectorUnitary U n).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (annihilationSector f n) = (annihilationSector (U f) n).comp
          (sectorUnitary U (n + 1)).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (tensorPower_span_dense (n + 1))
    rintro _ ⟨g, rfl⟩
    change sectorUnitary U n (annihilationSector f n (tensorPower (n + 1) g)) =
      annihilationSector (U f) n (sectorUnitary U (n + 1) (tensorPower (n + 1) g))
    rw [annihilationSector_tensorPower, map_smul, sectorUnitary_tensorPower,
      sectorUnitary_tensorPower, annihilationSector_tensorPower, U.inner_map_map]
  exact DFunLike.congr_fun h u

theorem sectorUnitary_creation (n : ℕ) (u : Sector n) :
    sectorUnitary U (n + 1) (creationSector f n u) =
      creationSector (U f) n (sectorUnitary U n u) := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨w, rfl⟩ := (sectorUnitary U (n + 1)).surjective v
  rw [LinearIsometryEquiv.inner_map_map, creationSector_pairing, creationSector_pairing,
    ← sectorUnitary_annihilation, LinearIsometryEquiv.inner_map_map]

theorem liftUnitary_mem_creation_iff (u : Space) :
    liftUnitary U u ∈ (creation (U f)).domain ↔ u ∈ (creation f).domain := by
  simp only [creation_domain_iff, liftUnitary_apply, ← sectorUnitary_creation U f,
    LinearIsometryEquiv.norm_map]

theorem liftUnitary_mem_annihilation_iff (u : Space) :
    liftUnitary U u ∈ (annihilation (U f)).domain ↔ u ∈ (annihilation f).domain := by
  simp only [annihilation_domain_iff, liftUnitary_apply, ← sectorUnitary_annihilation U f,
    LinearIsometryEquiv.norm_map]

/-- Second quantization as an operation on the square-root number domain. -/
def liftUnitaryRoot (u : NumberRoot) : NumberRoot :=
  ⟨liftUnitary U u.val, (liftUnitary_mem_numberPower_iff U (1 / 2) u.val).mpr u.property⟩

@[simp] theorem liftUnitaryRoot_coe (u : NumberRoot) :
    (liftUnitaryRoot U u : Space) = liftUnitary U (u : Space) := rfl

theorem liftUnitary_creation (u : NumberRoot) :
    liftUnitary U (creationOnRoot f u) = creationOnRoot (U f) (liftUnitaryRoot U u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [liftUnitary_apply, creationOnRoot_zero, map_zero]
  | succ n =>
    simp only [liftUnitary_apply, creationOnRoot_succ, liftUnitaryRoot_coe]
    exact sectorUnitary_creation U f n ((u : Space) n)

theorem liftUnitary_annihilation (u : NumberRoot) :
    liftUnitary U (annihilationOnRoot f u) = annihilationOnRoot (U f) (liftUnitaryRoot U u) := by
  apply lp.ext
  funext n
  simp only [liftUnitary_apply, annihilationOnRoot_apply, liftUnitaryRoot_coe]
  exact sectorUnitary_annihilation U f n ((u : Space) (n + 1))

theorem liftUnitary_field (u : NumberRoot) :
    liftUnitary U (field f u) = field (U f) (liftUnitaryRoot U u) := by
  rw [field_apply, map_add, liftUnitary_creation U f, liftUnitary_annihilation U f, field_apply]

theorem liftUnitary_weyl (u : Space) :
    liftUnitary U (weyl f u) = weyl (U f) (liftUnitary U u) := by
  let A := ((weyl f).trans (liftUnitary U)).toContinuousLinearEquiv.toContinuousLinearMap
  let B := ((liftUnitary U).trans (weyl (U f))).toContinuousLinearEquiv.toContinuousLinearMap
  have h : A = B := by
    apply exponential_ext
    intro g
    change liftUnitary U (weyl f (exponential g)) = weyl (U f) (liftUnitary U (exponential g))
    rw [weyl_exponential, map_smul, liftUnitary_exponential, liftUnitary_exponential,
      weyl_exponential, map_add]
    simp only [Weyl.coefficient, U.inner_map_map, U.norm_map]
  exact DFunLike.congr_fun h u

/-- Physical Fourier transform of the phonons, from position to momentum.
Its inverse acts on states in the library fiber. -/
def fourier : Space ≃ₗᵢ[ℂ] Space :=
  liftUnitary (MathPhys.L2.physicalFourier Momentum ℂ)

end Fock
