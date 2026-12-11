module

public import StrongCoupling.Classical.Hessian.Operator.Compactness

/-!
# The positive Gram operator of the electron response
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

/-- The forcing −2ψ I₁η, on the L² carrier. -/
def hessianElectronForcing (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E)) :
    L²₃ →L[ℂ] L²₃ := (-2 : ℂ) • hessianRieszProduct ψ h3

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))

/-- The Gram operator formed from the forcing and the reduced inverse. -/
def responseGramOperator : L²₃ →L[ℂ] L²₃ :=
  (hessianElectronForcing ψ h3).adjoint.comp
    ((reducedInverseL2 u hmass henergy r hr hpos hu).comp (hessianElectronForcing ψ h3))

/-- Its defining Gram identity uses the electron form and response. -/
theorem responseGramOperator_pairing (η ζ : L²₃) :
    ⟪η, responseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℂ =
      electronSesq u hmass henergy
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η)
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 ζ) := by
  let F := hessianElectronForcing ψ h3
  let R := reducedInverseL2 u hmass henergy r hr hpos hu
  calc
    _ = ⟪F η, R (F ζ)⟫_ℂ := F.adjoint_inner_right η (R (F ζ))
    _ = ⟪R (F η), F ζ⟫_ℂ :=
      (reducedInverseL2_hermitian u hmass henergy r hr hpos hu (F η) (F ζ)).symm
    _ = _ := by
      have hs := reducedInverseH1_spec u hmass henergy r hr hpos hu (F ζ)
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η)
        (hessianElectronResponse_mem u hmass henergy r hr hpos hu ψ h3 η)
      exact hs.symm

lemma responseGramOperator_diagonal (η : L²₃) :
    ⟪η, responseGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℂ =
      (electronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) : ℂ) := by
  rw [responseGramOperator_pairing, electronSesq_self]

lemma responseGramOperator_hermitian (η ζ : L²₃) :
    ⟪responseGramOperator u hmass henergy r hr hpos hu ψ h3 η, ζ⟫_ℂ =
      ⟪η, responseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℂ := by
  calc
    _ = star ⟪ζ, responseGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℂ :=
      (inner_conj_symm _ _).symm
    _ = _ := by
      rw [responseGramOperator_pairing, responseGramOperator_pairing]
      exact electronSesq_conj_symm u hmass henergy _ _

lemma responseGramOperator_positive :
    (responseGramOperator u hmass henergy r hr hpos hu ψ h3).IsPositive := by
  refine ⟨responseGramOperator_hermitian u hmass henergy r hr hpos hu ψ h3, ?_⟩
  intro η
  change 0 ≤ (⟪responseGramOperator u hmass henergy r hr hpos hu ψ h3 η, η⟫_ℂ).re
  rw [responseGramOperator_hermitian, responseGramOperator_diagonal, Complex.ofReal_re]
  exact electronForm_nonneg u hmass henergy _

lemma responseGramOperator_selfAdjoint :
    IsSelfAdjoint (responseGramOperator u hmass henergy r hr hpos hu ψ h3) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (responseGramOperator_hermitian u hmass henergy r hr hpos hu ψ h3)

/-- Factorization of the Gram operator through the H¹ response. -/
lemma responseGramOperator_factorization :
    responseGramOperator u hmass henergy r hr hpos hu ψ h3 =
      ((hessianElectronForcing ψ h3).adjoint.comp
        (coordinate 1 (MultiIndex.zero 1))).comp
          (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3) := by
  apply ContinuousLinearMap.ext
  intro η
  rfl

/-- Compactness of the response implies compactness of the Gram operator. -/
theorem isCompactOperator_responseGramOperator
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (e : HilbertBasis ℕ ℂ L²₃) :
    IsCompactOperator (responseGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  rw [responseGramOperator_factorization]
  let L : WeakSpace 1 →L[ℂ] L²₃ :=
    (hessianElectronForcing ψ h3).adjoint.comp
      (coordinate 1 (MultiIndex.zero 1))
  have ht : IsCompactOperator (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3) :=
    isCompactOperator_hessianElectronResponse (u := u) (hmass := hmass) (henergy := henergy)
      (r := r) (hr := hr) (hpos := hpos) (hu := hu) (ψ := ψ)
      (h1 := h1) (h2 := h2) (h3 := h3) (e := e)
  exact ht.clm_comp L

end StrongCoupling.Pekar

end
