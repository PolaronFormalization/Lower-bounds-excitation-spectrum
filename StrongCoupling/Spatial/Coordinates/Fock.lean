import StrongCoupling.Spatial.Fock.Weyl
import StrongCoupling.Spatial.Fock.Fields
import MathPhys.QFT.ParticleField.Basic
import MathPhys.QFT.Fock.Vacuum
import StrongCoupling.Fock.UnitaryField

/-!
# Bosonic fields in spatial coordinates

The spatial Fock space, vacuum and exponential vectors agree definitionally
with their counterparts in PolaronLibrary.
A comparison against diagonal tensor powers identifies the creation maps
sector by sector. Adjointness then identifies annihilation. Their maximal
domains agree, and the fields coincide on the common number-root domain.
-/

set_option autoImplicit false

open Spatial.Bosons

namespace Spatial.Coordinates

/-! ## Carriers and exponential vectors -/

theorem oneParticleSpace_eq : OneBoson = Fock.OneParticleSpace := rfl

theorem sector_eq : Sector = Fock.Sector := rfl

theorem space_eq : BosonicFockSpace = Fock.Space := rfl

theorem electronPhononSpace_eq : ElectronPhononSpace = ParticleField.Space := rfl

theorem vacuum_eq : vacuum = Fock.vacuum := rfl

theorem tensorPower_eq (n : ℕ) (f : OneBoson) :
    tensorPower n f = Fock.tensorPower n f := by cases n <;> rfl

theorem exponentialVector_eq (f : OneBoson) :
    exponentialVector f = Fock.exponential f := rfl

/-! ## Number and field operators -/

theorem scalarDiagonal_eq (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] (a : ℕ → ℝ) :
    scalarDiagonal E a = lp.diagonal E a := rfl

private theorem numberPowerCoefficient_eq (s : ℝ) :
    numberPowerCoefficient s = fun n : ℕ => (n : ℝ) ^ s := by
  funext n
  by_cases hs : s = 0 <;> simp [numberPowerCoefficient, hs]

theorem numberPower_same_graph (s : ℝ) (u v : BosonicFockSpace) :
    (u, v) ∈ (numberPower Sector s).graph ↔ (u, v) ∈ (Fock.numberPower s).graph := by
  rw [numberPower, numberPowerCoefficient_eq, scalarDiagonal_eq]
  rfl

theorem numberPower_same_domain (s : ℝ) (u : BosonicFockSpace) :
    u ∈ (numberPower Sector s).domain ↔ u ∈ (Fock.numberPower s).domain := by
  rw [numberPower, numberPowerCoefficient_eq, scalarDiagonal_eq]
  rfl

theorem numberPower_same_action (s : ℝ) (u : BosonicFockSpace)
    (h : u ∈ (numberPower Sector s).domain) (h' : u ∈ (Fock.numberPower s).domain) :
    numberPower Sector s ⟨u, h⟩ = Fock.numberPower s ⟨u, h'⟩ := by
  apply lp.ext
  funext n
  change ((numberPowerCoefficient s n : ℂ) • u n) = (((n : ℝ) ^ s : ℝ) : ℂ) • u n
  by_cases hs : s = 0 <;> simp [numberPowerCoefficient, hs]

theorem creationSector_apply (f : OneBoson) (n : ℕ) (u : Sector n) :
    sectorCreation ordinarySectorKernel (ordinaryKernel f) n u = Fock.creationSector f n u := by
  refine Fock.tensorPower_inner_ext (n := n + 1)
    (u := sectorCreation ordinarySectorKernel (ordinaryKernel f) n u)
    (v := Fock.creationSector f n u) ?_
  intro g
  have h₁ := sectorCreation_pairing ordinarySectorKernel (ordinaryKernel f) n u (tensorPower (n + 1) g)
  have h₂ := Fock.creationSector_pairing f n u (Fock.tensorPower (n + 1) g)
  rw [exponentialTensor_annihilation] at h₁
  rw [Fock.annihilationSector_tensorPower] at h₂
  exact h₁.trans h₂.symm

theorem annihilationSector_apply (f : OneBoson) (n : ℕ) (u : Sector (n + 1)) :
    sectorAnnihilation ordinarySectorKernel (ordinaryKernel f) n u = Fock.annihilationSector f n u := by
  apply ext_inner_left ℂ
  intro v
  have h₁ := sectorCreation_pairing ordinarySectorKernel (ordinaryKernel f) n v u
  rw [creationSector_apply] at h₁
  exact h₁.symm.trans (Fock.creationSector_pairing f n v u)

theorem creation_domain (f : OneBoson) (u : BosonicFockSpace) :
    u ∈ (ordinaryCreation f).domain ↔ u ∈ (Fock.creation f).domain := by
  have h := ordinaryCreation_domain f u
  simp only [creationSector_apply] at h
  exact h.trans (Fock.creation_domain_iff f u).symm

theorem annihilation_domain (f : OneBoson) (u : BosonicFockSpace) :
    u ∈ (ordinaryAnnihilation f).domain ↔ u ∈ (Fock.annihilation f).domain := by
  have h := ordinaryAnnihilation_domain f u
  simp only [annihilationSector_apply] at h
  exact h.trans (Fock.annihilation_domain_iff f u).symm

theorem creation_apply (f : OneBoson) (u : BosonicFockSpace)
    (h : u ∈ (ordinaryCreation f).domain) (h' : u ∈ (Fock.creation f).domain) :
    ordinaryCreation f ⟨u, h⟩ = Fock.creation f ⟨u, h'⟩ := by
  apply lp.ext
  funext n
  cases n with
  | zero => exact (ordinaryCreation_zero f ⟨u, h⟩).trans (Fock.creation_zero f ⟨u, h'⟩).symm
  | succ n =>
    exact (ordinaryCreation_succ f ⟨u, h⟩ n).trans
      ((creationSector_apply f n (u n)).trans (Fock.creation_succ f ⟨u, h'⟩ n).symm)

theorem annihilation_apply (f : OneBoson) (u : BosonicFockSpace)
    (h : u ∈ (ordinaryAnnihilation f).domain) (h' : u ∈ (Fock.annihilation f).domain) :
    ordinaryAnnihilation f ⟨u, h⟩ = Fock.annihilation f ⟨u, h'⟩ := by
  apply lp.ext
  funext n
  exact (ordinaryAnnihilation_apply f ⟨u, h⟩ n).trans
    ((annihilationSector_apply f n (u (n + 1))).trans (Fock.annihilation_apply f ⟨u, h'⟩ n).symm)

theorem field_domain (f : OneBoson) (u : BosonicFockSpace) :
    u ∈ (ordinaryField f).domain ↔ u ∈ (Fock.field f).domain :=
  numberPower_same_domain (1 / 2) u

theorem field_apply (f : OneBoson) (u : BosonicFockSpace)
    (h : u ∈ (ordinaryField f).domain) (h' : u ∈ (Fock.field f).domain) :
    ordinaryField f ⟨u, h⟩ = Fock.field f ⟨u, h'⟩ := by
  have h₁ := creation_apply f u (ordinaryCreationRootInput f ⟨u, h⟩).property
    (Fock.creation_mem_root f ⟨u, h'⟩)
  have h₂ := annihilation_apply f u (ordinaryAnnihilationRootInput f ⟨u, h⟩).property
    (Fock.annihilation_mem_root f ⟨u, h'⟩)
  exact (ordinaryField_action f ⟨u, h⟩).trans
    ((add_comm _ _).trans (congrArg₂ (· + ·) h₁ h₂))

/-! ## Weyl unitaries -/

theorem weyl_apply (f : OneBoson) (u : BosonicFockSpace) : weylUnitary f u = Fock.weyl f u := by
  apply Fock.exponential_inner_ext
  intro g
  have h₁ := (weylUnitary f).inner_map_eq_flip u (exponentialVector g)
  have h₂ := (Fock.weyl f).inner_map_eq_flip (show Fock.Space from u) (Fock.exponential g)
  rw [weylUnitary_symm, weylUnitary_exponential, inner_smul_right] at h₁
  rw [Fock.weyl_symm, Fock.weyl_exponential, inner_smul_right] at h₂
  exact h₁.trans h₂.symm

end Spatial.Coordinates
