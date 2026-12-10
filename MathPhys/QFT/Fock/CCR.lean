module

public import MathPhys.QFT.Fock.CCRCore

/-!
# Canonical commutation relations

The mixed creation-annihilation identity holds on the entire number-form
domain. Its diagonal gives the exact difference of the creation and
annihilation squared norms. On the number-operator domain both products
are defined, so the same pairing identity yields the operator commutator.

The proof extends the concrete vacuum and Weyl calculation from
exponential vectors using their density in complete number-root coordinates.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

theorem CCR.defect_eq_zero (f g : OneParticleSpace) (u v : NumberRoot) :
    CCR.defect f g u v = 0 := by
  let T : Space →L[ℂ] ℂ :=
    (innerSL ℂ (creationOnRoot f u)).comp (numberEnergy.creationMap g) -
      (innerSL ℂ (annihilationOnRoot g u)).comp (numberEnergy.annihilationMap f) -
      ⟪f, g⟫_ℂ • (innerSL ℂ (u : Space)).comp numberEmbedding
  have hT : T = 0 := by
    apply ContinuousLinearMap.ext_on
      (weightedExponential_span_dense (1 / 2) (by norm_num) ⊤ (by simp))
    rintro x ⟨h, rfl⟩
    change CCR.defect f g u
      (numberInput (weightedExponential (1 / 2) (by norm_num) h)) = 0
    have he : numberInput (weightedExponential (1 / 2) (by norm_num) h) =
        exponentialRoot h := Subtype.ext (numberEmbedding_weightedExponential h)
    rw [he]
    exact CCR.defect_exponential f g h u
  have h := congrArg (fun A : Space →L[ℂ] ℂ => A (numberRootCoordinates v)) hT
  change CCR.defect f g u (numberInput (numberRootCoordinates v)) = 0 at h
  rwa [numberInput_coordinates] at h

/-- The weak mixed canonical commutation relation on `D(N¹ᐟ²)`. -/
theorem creation_annihilation_inner (f g : OneParticleSpace) (u v : NumberRoot) :
    ⟪creationOnRoot f u, creationOnRoot g v⟫_ℂ =
      ⟪annihilationOnRoot g u, annihilationOnRoot f v⟫_ℂ +
        ⟪f, g⟫_ℂ * ⟪(u : Space), (v : Space)⟫_ℂ := by
  have h := CCR.defect_eq_zero f g u v
  unfold CCR.defect at h
  linear_combination h

/-- Creation adds exactly `‖f‖² ‖u‖²` to the annihilation squared norm. -/
theorem creation_norm_sq (f : OneParticleSpace) (u : NumberRoot) :
    ‖creationOnRoot f u‖ ^ 2 =
      ‖annihilationOnRoot f u‖ ^ 2 + ‖f‖ ^ 2 * ‖(u : Space)‖ ^ 2 := by
  have h := creation_annihilation_inner f f u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- Both products exist on `D(N)`, and their difference is the scalar inner product. -/
theorem annihilation_creation_commutator (f g : OneParticleSpace) (u : number.domain) :
    annihilationOnRoot f (creationNumberRoot g u) =
      creationOnRoot g (annihilationNumberRoot f u) + ⟪f, g⟫_ℂ • (u : Space) := by
  apply numberEmbedding_dense.eq_of_inner_right ℂ
  intro x
  have h := creation_annihilation_inner f g (numberInput x) (numberRootInput u)
  rw [← creationNumberRoot_coe, creationOnRoot_pairing,
    ← annihilationNumberRoot_coe, annihilationOnRoot_pairing] at h
  simpa only [numberInput_coe, numberRootInput_coe, inner_add_right,
    inner_smul_right] using h

/-- The same norm identity in any complete kinetic-energy coordinates. -/
theorem KineticEnergy.creationMap_norm_sq
    {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
    (d : KineticEnergy Q ι) (f : OneParticleSpace) (u : Q) :
    ‖d.creationMap f u‖ ^ 2 =
      ‖d.annihilationMap f u‖ ^ 2 + ‖f‖ ^ 2 * ‖d.energy.embedding u‖ ^ 2 := by
  simpa only [KineticEnergy.creationMap_apply, KineticEnergy.annihilationMap_apply,
    d.numberInput_coe] using creation_norm_sq f (d.numberInput u)

end Fock
