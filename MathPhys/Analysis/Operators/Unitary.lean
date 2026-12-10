module

public import MathPhys.Analysis.Operators.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Unitary conjugation of unbounded operators

For a unitary map `U : H ≃ₗᵢ[ℂ] K`, `A.unitaryConj U` means `U A U⁻¹`.
Its domain is exactly the image of the original domain under `U`.
We prove the graph identity, invariance of closedness and density, and
compatibility with adjoints. The two ambient Hilbert spaces may differ.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Restriction of the inverse unitary to the transported operator domain. -/
def unitaryInput (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    A.domain.comap U.symm.toLinearMap →ₗ[ℂ] A.domain where
  toFun u := ⟨U.symm (u : K), u.property⟩
  map_add' u v := Subtype.ext (U.symm.map_add (u : K) (v : K))
  map_smul' c u := Subtype.ext (U.symm.map_smul c (u : K))

@[simp] theorem unitaryInput_coe (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K)
    (u : A.domain.comap U.symm.toLinearMap) :
    (A.unitaryInput U u : H) = U.symm (u : K) := rfl

/-- Unitary conjugation `U A U⁻¹`, on the exact transported domain. -/
def unitaryConj (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) : K →ₗ.[ℂ] K where
  domain := A.domain.comap U.symm.toLinearMap
  toFun := U.toLinearMap.comp (A.toFun.comp (A.unitaryInput U))

@[simp] theorem unitaryConj_apply (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K)
    (u : (A.unitaryConj U).domain) :
    A.unitaryConj U u = U (A (A.unitaryInput U u)) := rfl

/-- The transformed domain is the image of the original domain. -/
theorem unitaryConj_domain (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).domain = A.domain.map U.toLinearMap := by
  ext x
  constructor
  · intro hx
    exact ⟨U.symm x, hx, U.apply_symm_apply x⟩
  · rintro ⟨y, hy, hx⟩
    change U.symm x ∈ A.domain
    rw [← hx]
    change U.symm (U y) ∈ A.domain
    rwa [U.symm_apply_apply]

/-- Both coordinates of the graph transform by the same unitary. -/
theorem unitaryConj_graph_iff (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) (p : K × K) :
    p ∈ (A.unitaryConj U).graph ↔ (U.symm p.1, U.symm p.2) ∈ A.graph := by
  constructor
  · intro hp
    obtain ⟨u, hu, hval⟩ := (A.unitaryConj U).mem_graph_iff.mp hp
    refine A.mem_graph_iff.mpr ⟨A.unitaryInput U u, congrArg U.symm hu, ?_⟩
    have he := congrArg U.symm hval
    change U.symm (U (A (A.unitaryInput U u))) = U.symm p.2 at he
    rwa [U.symm_apply_apply] at he
  · intro hp
    obtain ⟨v, hv, hval⟩ := A.mem_graph_iff.mp hp
    change (v : H) = U.symm p.1 at hv
    change A v = U.symm p.2 at hval
    let u : (A.unitaryConj U).domain := ⟨p.1, by
      change U.symm p.1 ∈ A.domain
      rw [← hv]
      exact v.property⟩
    refine (A.unitaryConj U).mem_graph_iff.mpr ⟨u, rfl, ?_⟩
    have he : A.unitaryInput U u = v := Subtype.ext hv.symm
    change U (A (A.unitaryInput U u)) = p.2
    rw [he, hval, U.apply_symm_apply]

/-- Conjugation by the inverse unitary recovers the whole original operator. -/
@[simp] theorem unitaryConj_symm (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (A.unitaryConj U).unitaryConj U.symm = A := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  intro p
  simp only [unitaryConj_graph_iff, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.symm_apply_apply]

/-- Unitary conjugation preserves closedness. -/
theorem unitaryConj_isClosed (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) (hA : A.IsClosed) :
    (A.unitaryConj U).IsClosed := by
  have he : ((A.unitaryConj U).graph : Set (K × K)) =
      (fun p : K × K => (U.symm p.1, U.symm p.2)) ⁻¹' (A.graph : Set (H × H)) :=
    Set.ext (A.unitaryConj_graph_iff U)
  change _root_.IsClosed ((A.unitaryConj U).graph : Set (K × K))
  rw [he]
  exact hA.preimage ((U.symm.continuous.comp continuous_fst).prodMk
    (U.symm.continuous.comp continuous_snd))

/-- A dense domain remains dense after unitary transport. -/
theorem unitaryConj_dense (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K)
    (hA : Dense (A.domain : Set H)) : Dense ((A.unitaryConj U).domain : Set K) := by
  change Dense (U.symm ⁻¹' (A.domain : Set H))
  exact hA.preimage U.symm.toHomeomorph.isOpenMap

/-- The weak adjoint equation transforms without changing its quantifiers. -/
theorem unitaryConj_pairing_iff (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) (y w : K) :
    (∀ u : (A.unitaryConj U).domain, ⟪A.unitaryConj U u, y⟫_ℂ = ⟪(u : K), w⟫_ℂ) ↔
    (∀ v : A.domain, ⟪A v, U.symm y⟫_ℂ = ⟪(v : H), U.symm w⟫_ℂ) := by
  constructor
  · intro h v
    let u : (A.unitaryConj U).domain := ⟨U (v : H), by
      change U.symm (U (v : H)) ∈ A.domain
      simpa only [U.symm_apply_apply] using v.property⟩
    have hv : A.unitaryInput U u = v := Subtype.ext (U.symm_apply_apply (v : H))
    have he := h u
    change ⟪U (A (A.unitaryInput U u)), y⟫_ℂ = ⟪U (v : H), w⟫_ℂ at he
    rwa [hv, U.inner_map_eq_flip, U.inner_map_eq_flip] at he
  · intro h u
    rw [unitaryConj_apply, U.inner_map_eq_flip, h]
    change ⟪U.symm (u : K), U.symm w⟫_ℂ = ⟪(u : K), w⟫_ℂ
    exact U.symm.inner_map_map (u : K) w

variable [CompleteSpace H] [CompleteSpace K]

/-- Taking adjoints commutes with unitary conjugation. -/
theorem unitaryConj_adjoint (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K)
    (hA : Dense (A.domain : Set H)) :
    (A.unitaryConj U).adjoint = A.adjoint.unitaryConj U := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  intro p
  rw [adjoint_graph_iff (A.unitaryConj U) (A.unitaryConj_dense U hA),
    unitaryConj_graph_iff, adjoint_graph_iff A hA]
  exact A.unitaryConj_pairing_iff U p.1 p.2

/-- Self-adjointness is preserved by unitary conjugation. -/
theorem unitaryConj_isSelfAdjoint (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] K)
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (A.unitaryConj U) := by
  rw [isSelfAdjoint_def, unitaryConj_adjoint A U hA.dense_domain, isSelfAdjoint_def.mp hA]

end LinearPMap

namespace ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Bounded unitary conjugation, with the same `U R U⁻¹` orientation. -/
def unitaryConj (R : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) : K →L[ℂ] K :=
  U.toLinearIsometry.toContinuousLinearMap.comp
    (R.comp U.symm.toLinearIsometry.toContinuousLinearMap)

@[simp] theorem unitaryConj_apply (R : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) (f : K) :
    R.unitaryConj U f = U (R (U.symm f)) := rfl

@[simp] theorem unitaryConj_symm (R : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (R.unitaryConj U).unitaryConj U.symm = R := by
  ext f
  simp only [unitaryConj_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.symm_apply_apply]

end ContinuousLinearMap
