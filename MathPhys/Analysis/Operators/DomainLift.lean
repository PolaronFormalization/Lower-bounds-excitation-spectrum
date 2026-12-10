module

public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Bounded maps on complete embedded domains

Let a complete normed space be embedded injectively and continuously
in an ambient normed space. An ambient bounded map preserving the image
has a unique linear lift to domain coordinates. Its graph is closed,
so the lift is bounded. An ambient bounded equivalence preserving the
image in both directions lifts to a bounded equivalence as well.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 Q H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  (J : Q →L[𝕜] H) (hJ : Function.Injective J)
  (A : H →L[𝕜] H) (hA : ∀ u, A (J u) ∈ J.range)

/-- The unique linear map in domain coordinates, with its range obligation supplied explicitly. -/
def domainLiftLinear : Q →ₗ[𝕜] Q :=
  (LinearEquiv.ofInjective J.toLinearMap hJ).symm.toLinearMap.comp
    ((A.toLinearMap.comp J.toLinearMap).codRestrict J.range hA)

theorem domainLiftLinear_embedding (u : Q) : J (domainLiftLinear J hJ A hA u) = A (J u) :=
  LinearEquiv.ofInjective_symm_apply J.toLinearMap (h := hJ) _

theorem domainLiftLinear_isClosed :
    IsClosed ((domainLiftLinear J hJ A hA).graph : Set (Q × Q)) := by
  have he : ((domainLiftLinear J hJ A hA).graph : Set (Q × Q)) =
      {p | A (J p.1) = J p.2} := by
    ext p
    change p.2 = domainLiftLinear J hJ A hA p.1 ↔ A (J p.1) = J p.2
    constructor
    · intro h
      rw [h,domainLiftLinear_embedding]
    · intro h
      exact (hJ ((domainLiftLinear_embedding J hJ A hA p.1).trans h)).symm
  rw [he]
  exact isClosed_eq (A.continuous.comp (J.continuous.comp continuous_fst))
    (J.continuous.comp continuous_snd)

variable [CompleteSpace Q]

/-- Closed graph upgrades the actual domain lift to a bounded map. -/
def domainLift : Q →L[𝕜] Q := ofIsClosedGraph (domainLiftLinear_isClosed J hJ A hA)

theorem domainLift_embedding (u : Q) : J (domainLift J hJ A hA u) = A (J u) :=
  domainLiftLinear_embedding J hJ A hA u

theorem domainLift_unique (B : Q →L[𝕜] Q) (hB : ∀ u, J (B u) = A (J u)) :
    domainLift J hJ A hA = B := by
  ext u
  exact hJ ((domainLift_embedding J hJ A hA u).trans (hB u).symm)

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {𝕜 Q H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  (J : Q →L[𝕜] H) (hJ : Function.Injective J)
  (U : H ≃L[𝕜] H) (hU : ∀ u, U (J u) ∈ J.range)
  (hU' : ∀ u, U.symm (J u) ∈ J.range)

/-- A bounded ambient equivalence preserving the image in both directions lifts to the domain. -/
def domainLift : Q ≃L[𝕜] Q where
  toLinearEquiv :=
    { (J.domainLift hJ (U : H →L[𝕜] H) hU).toLinearMap with
      invFun := J.domainLift hJ (U.symm : H →L[𝕜] H) hU'
      left_inv := by
        intro u
        apply hJ
        calc
          _ = U.symm (J (J.domainLift hJ (U : H →L[𝕜] H) hU u)) :=
            J.domainLift_embedding hJ (U.symm : H →L[𝕜] H) hU' _
          _ = U.symm (U (J u)) := congrArg U.symm (J.domainLift_embedding hJ (U : H →L[𝕜] H) hU u)
          _ = J u := U.symm_apply_apply _
      right_inv := by
        intro u
        apply hJ
        calc
          _ = U (J (J.domainLift hJ (U.symm : H →L[𝕜] H) hU' u)) :=
            J.domainLift_embedding hJ (U : H →L[𝕜] H) hU _
          _ = U (U.symm (J u)) := congrArg U (J.domainLift_embedding hJ (U.symm : H →L[𝕜] H) hU' u)
          _ = J u := U.apply_symm_apply _ }
  continuous_toFun := (J.domainLift hJ (U : H →L[𝕜] H) hU).continuous
  continuous_invFun := (J.domainLift hJ (U.symm : H →L[𝕜] H) hU').continuous

theorem domainLift_embedding (u : Q) : J (domainLift J hJ U hU hU' u) = U (J u) :=
  J.domainLift_embedding hJ (U : H →L[𝕜] H) hU u

theorem domainLift_symm_embedding (u : Q) : J ((domainLift J hJ U hU hU').symm u) = U.symm (J u) :=
  J.domainLift_embedding hJ (U.symm : H →L[𝕜] H) hU' u

end ContinuousLinearEquiv
