module

public import MathPhys.Analysis.Operators.Core
public import MathPhys.Analysis.Operators.Unitary

/-!
# Unitary transport of operator cores

The same unitary acts on both graph coordinates. It therefore carries a
core of a closed operator to a core of its conjugate, with no change of
domain or graph approximation requirements.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LinearPMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A unitary carries a core to the image core of the conjugated operator. -/
theorem HasCore.unitaryConj {A : H →ₗ.[ℂ] H} {C : Submodule ℂ H}
    (h : A.HasCore C) (hA : A.IsClosed) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).HasCore (C.map U.toLinearMap) := by
  apply hasCore_of_approximation _ (A.unitaryConj_isClosed U hA) _
  · rw [unitaryConj_domain]
    exact Submodule.map_mono h.le_domain
  intro u
  obtain ⟨v, hv, hv₁, hv₂⟩ := h.approximation hA (A.unitaryInput U u)
  let w (n : ℕ) : (A.unitaryConj U).domain := ⟨U (v n : H), by
    change U.symm (U (v n : H)) ∈ A.domain
    simpa only [U.symm_apply_apply] using (v n).property⟩
  have hw (n : ℕ) : A.unitaryInput U (w n) = v n :=
    Subtype.ext (U.symm_apply_apply (v n : H))
  refine ⟨w, fun n => ⟨(v n : H), hv n, rfl⟩, ?_, ?_⟩
  · have ht := (U.continuous.tendsto (A.unitaryInput U u : H)).comp hv₁
    change Tendsto (fun n => U (v n : H)) atTop (𝓝 (U (U.symm (u : K)))) at ht
    simpa only [U.apply_symm_apply] using ht
  · have ht := (U.continuous.tendsto (A (A.unitaryInput U u))).comp hv₂
    simpa only [unitaryConj_apply, hw, Function.comp_def] using ht

/-- Core transport is reversible under the inverse unitary. -/
theorem hasCore_unitaryConj_iff (A : H →ₗ.[ℂ] H) (hA : A.IsClosed)
    (C : Submodule ℂ H) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).HasCore (C.map U.toLinearMap) ↔ A.HasCore C := by
  refine ⟨fun h => ?_, fun h => h.unitaryConj hA U⟩
  have hc := h.unitaryConj (A.unitaryConj_isClosed U hA) U.symm
  have hm : (C.map U.toLinearMap).map U.symm.toLinearMap = C := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      change U.symm (U z) ∈ C
      rw [U.symm_apply_apply]
      exact hz
    · intro hx
      exact ⟨U x, ⟨x, hx, rfl⟩, U.symm_apply_apply x⟩
  simpa only [unitaryConj_symm, hm] using hc

end LinearPMap
