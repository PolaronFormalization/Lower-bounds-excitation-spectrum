module

public import MathPhys.QFT.Fock.CCR

/-!
# Commutation of two creations or two annihilations

The weak pairing for two annihilations is invariant under Weyl displacement
and vanishes against the vacuum. Density of exponential vectors in the
number-form domain proves it everywhere. Adjoint pairings then give both
same-species operator relations on the maximal number domain, where the
intermediate creation and annihilation outputs have proved root domains.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock
namespace CCR

def sameDefect (f g : OneParticleSpace) (u v : NumberRoot) : ℂ :=
  ⟪creationOnRoot f u, annihilationOnRoot g v⟫_ℂ -
    ⟪creationOnRoot g u, annihilationOnRoot f v⟫_ℂ

theorem sameDefect_smul_right (f g : OneParticleSpace) (u v : NumberRoot) (c : ℂ) :
    sameDefect f g u (c • v) = c * sameDefect f g u v := by
  simp only [sameDefect, map_smul, inner_smul_right]
  ring

theorem sameDefect_weyl (f g h : OneParticleSpace) (u v : NumberRoot) :
    sameDefect f g (weylRootInput h u) (weylRootInput h v) = sameDefect f g u v := by
  simp only [sameDefect, weyl_creation, weyl_annihilation,
    LinearIsometryEquiv.inner_map_map, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_conj_symm, creationOnRoot_pairing]
  ring

theorem sameDefect_vacuum (f g : OneParticleSpace) (u : NumberRoot) :
    sameDefect f g u vacuumInput = 0 := by
  simp only [sameDefect, annihilation_vacuum, inner_zero_right, sub_self]

theorem sameDefect_exponential (f g h : OneParticleSpace) (u : NumberRoot) :
    sameDefect f g u (exponentialRoot h) = 0 := by
  have hu : weylRootInput h (weylRootInput (-h) u) = u := by
    apply Subtype.ext
    simp only [weylRootInput_coe]
    rw [← weyl_symm, LinearIsometryEquiv.apply_symm_apply]
  have hv : weylRootInput h vacuumInput = Weyl.coefficient h 0 • exponentialRoot h := by
    apply Subtype.ext
    rw [weylRootInput_coe, vacuumInput_coe, ← exponential_zero, weyl_exponential]
    simp only [zero_add, Submodule.coe_smul, exponentialRoot_coe]
  have he := sameDefect_weyl f g h (weylRootInput (-h) u) vacuumInput
  rw [hu, hv, sameDefect_smul_right, sameDefect_vacuum] at he
  exact (mul_eq_zero.mp he).resolve_left (by unfold Weyl.coefficient; exact Complex.exp_ne_zero _)

theorem sameDefect_eq_zero (f g : OneParticleSpace) (u v : NumberRoot) :
    sameDefect f g u v = 0 := by
  let T : Space →L[ℂ] ℂ :=
    (innerSL ℂ (creationOnRoot f u)).comp (numberEnergy.annihilationMap g) -
      (innerSL ℂ (creationOnRoot g u)).comp (numberEnergy.annihilationMap f)
  have hT : T = 0 := by
    apply ContinuousLinearMap.ext_on
      (weightedExponential_span_dense (1 / 2) (by norm_num) ⊤ (by simp))
    rintro x ⟨h, rfl⟩
    change sameDefect f g u
      (numberInput (weightedExponential (1 / 2) (by norm_num) h)) = 0
    have he : numberInput (weightedExponential (1 / 2) (by norm_num) h) =
        exponentialRoot h := Subtype.ext (numberEmbedding_weightedExponential h)
    rw [he]
    exact sameDefect_exponential f g h u
  have h := congrArg (fun A : Space →L[ℂ] ℂ => A (numberRootCoordinates v)) hT
  change sameDefect f g u (numberInput (numberRootCoordinates v)) = 0 at h
  rwa [numberInput_coordinates] at h

end CCR

/-- The weak same-species commutation relation on the entire number-form domain. -/
theorem creation_annihilation_inner_comm (f g : OneParticleSpace) (u v : NumberRoot) :
    ⟪creationOnRoot f u, annihilationOnRoot g v⟫_ℂ =
      ⟪creationOnRoot g u, annihilationOnRoot f v⟫_ℂ :=
  sub_eq_zero.mp (CCR.sameDefect_eq_zero f g u v)

/-- The two actual annihilation products commute on `D(N)`. -/
theorem annihilation_comm (f g : OneParticleSpace) (u : number.domain) :
    annihilationOnRoot f (annihilationNumberRoot g u) =
      annihilationOnRoot g (annihilationNumberRoot f u) := by
  apply numberEmbedding_dense.eq_of_inner_right ℂ
  intro x
  have h := creation_annihilation_inner_comm f g (numberInput x) (numberRootInput u)
  rw [← annihilationNumberRoot_coe, ← annihilationNumberRoot_coe,
    creationOnRoot_pairing, creationOnRoot_pairing] at h
  simpa only [numberInput_coe] using h

/-- The two actual creation products commute on `D(N)`. -/
theorem creation_comm (f g : OneParticleSpace) (u : number.domain) :
    creationOnRoot f (creationNumberRoot g u) =
      creationOnRoot g (creationNumberRoot f u) := by
  apply numberEmbedding_dense.eq_of_inner_left ℂ
  intro x
  have h := creation_annihilation_inner_comm g f (numberRootInput u) (numberInput x)
  rw [← creationNumberRoot_coe, ← creationNumberRoot_coe,
    ← creationOnRoot_pairing, ← creationOnRoot_pairing] at h
  simpa only [numberInput_coe] using h

end Fock
