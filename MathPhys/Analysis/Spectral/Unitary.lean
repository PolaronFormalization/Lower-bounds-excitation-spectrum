module

public import MathPhys.Analysis.Operators.Unitary
public import MathPhys.Analysis.Spectral.Eigenvalues
public import MathPhys.Analysis.Spectral.GroundEnergy

/-!
# Spectral invariance under unitary changes of coordinates

Conjugating an unbounded operator by a unitary conjugates its bounded
resolvents and preserves its spectrum, eigenvalues, and spectral infimum.
The statements use the whole transported operator domain and allow different
ambient Hilbert spaces. No spectral theorem or formal operator sum is assumed.
-/

@[expose] public section

noncomputable section

namespace LinearPMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A bounded resolvent conjugates with its unbounded operator. -/
theorem IsResolvent.unitaryConj {A : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (hR : A.IsResolvent z R) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).IsResolvent z (R.unitaryConj U) := by
  have hmem (f : K) : R.unitaryConj U f ∈ (A.unitaryConj U).domain := by
    change U.symm (U (R (U.symm f))) ∈ A.domain
    rw [U.symm_apply_apply]
    exact hR.mem_domain (U.symm f)
  refine ⟨hmem, ?_, ?_⟩
  · intro f
    let u : (A.unitaryConj U).domain := ⟨R.unitaryConj U f, hmem f⟩
    have hu : A.unitaryInput U u = hR.input (U.symm f) :=
      Subtype.ext (U.symm_apply_apply (R (U.symm f)))
    have he := hR.shift_input (U.symm f)
    change A (hR.input (U.symm f)) - z • R (U.symm f) = U.symm f at he
    change U (A (A.unitaryInput U u)) - z • U (R (U.symm f)) = f
    rw [hu]
    calc
      _ = U (A (hR.input (U.symm f)) - z • R (U.symm f)) := by
        rw [U.map_sub, U.map_smul]
      _ = U (U.symm f) := congrArg U he
      _ = f := U.apply_symm_apply f
  · intro u
    have he : U.symm ((A.unitaryConj U).shift z u) =
        A.shift z (A.unitaryInput U u) := by
      change U.symm (U (A (A.unitaryInput U u)) - z • (u : K)) =
        A (A.unitaryInput U u) - z • U.symm (u : K)
      rw [U.symm.map_sub, U.symm.map_smul, U.symm_apply_apply]
    change U (R (U.symm ((A.unitaryConj U).shift z u))) = (u : K)
    rw [he, hR.right_inv]
    exact U.apply_symm_apply (u : K)

/-- The complex resolvent set is unchanged by unitary conjugation. -/
theorem complexResolventSet_unitaryConj (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).complexResolventSet = A.complexResolventSet := by
  ext z
  constructor
  · rintro ⟨R, hR⟩
    have h := hR.unitaryConj U.symm
    rw [unitaryConj_symm] at h
    exact ⟨R.unitaryConj U.symm, h⟩
  · rintro ⟨R, hR⟩
    exact ⟨R.unitaryConj U, hR.unitaryConj U⟩

theorem complexSpectrum_unitaryConj (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).complexSpectrum = A.complexSpectrum := by
  simp only [complexSpectrum, complexResolventSet_unitaryConj]

theorem realResolventSet_unitaryConj (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).realResolventSet = A.realResolventSet := by
  simp only [realResolventSet, complexResolventSet_unitaryConj]

theorem realSpectrum_unitaryConj (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).realSpectrum = A.realSpectrum := by
  simp only [realSpectrum, realResolventSet_unitaryConj]

/-- Unitary transport carries a nonzero eigenvector to a nonzero eigenvector. -/
theorem HasEigenvalue.unitaryConj {A : H →ₗ.[ℂ] H} {E : ℝ}
    (h : A.HasEigenvalue E) (U : H ≃ₗᵢ[ℂ] K) : (A.unitaryConj U).HasEigenvalue E := by
  obtain ⟨v, hv, hAv⟩ := h
  let u : (A.unitaryConj U).domain := ⟨U (v : H), by
    change U.symm (U (v : H)) ∈ A.domain
    simpa only [U.symm_apply_apply] using v.property⟩
  have hu : A.unitaryInput U u = v := Subtype.ext (U.symm_apply_apply (v : H))
  refine ⟨u, ?_, ?_⟩
  · intro hz
    change U (v : H) = 0 at hz
    exact hv (U.injective (hz.trans U.map_zero.symm))
  · change U (A (A.unitaryInput U u)) = (E : ℂ) • U (v : H)
    rw [hu, hAv, U.map_smul]

theorem hasEigenvalue_unitaryConj_iff (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) (E : ℝ) :
    (A.unitaryConj U).HasEigenvalue E ↔ A.HasEigenvalue E := by
  constructor
  · intro h
    have h' := h.unitaryConj U.symm
    rwa [unitaryConj_symm] at h'
  · exact fun h => h.unitaryConj U

/-- Equal real spectra give equal spectral infima. -/
theorem groundEnergy_unitaryConj (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).groundEnergy = A.groundEnergy := by
  simp only [groundEnergy, realSpectrum_unitaryConj]

end LinearPMap
