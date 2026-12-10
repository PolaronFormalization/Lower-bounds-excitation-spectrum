module

public import Froehlich.Gross.Cancellation
public import Froehlich.Fiber.CutoffLimit
public import MathPhys.QFT.Fock.FormContinuity

/-!
# Gross cancellation on the full fiber energy domain

The ultraviolet interaction, the regular field of the dressing, and the
momentum commutator of its first moments sum to the low-momentum cutoff
field. The identity follows first for the actual finite L² coefficients
and then by their proved limits. No singular coefficient is treated as an
ordinary one-particle vector.
-/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal Topology

namespace Froehlich.Fiber.Gross

theorem cutoff_form_cancel (α : ℝ≥0) (K : ℝ) (hK : 0 < K) {Λ : ℝ} (hKΛ : K ≤ Λ)
    (P : Fock.Momentum) :
    cutoffInteraction α Λ P +
      (kineticEnergy P).fieldForm (Froehlich.Gross.cutoffCoefficientL2 α K hK Λ) +
      (kineticEnergy P).momentumForm (Froehlich.Gross.cutoffMomentumCoefficient α K hK Λ) =
        cutoffInteraction α K P := by
  have h := (kineticEnergy P).momentumForm_eq_fieldForm
    (kineticSymbol P) (fun j k => k j) (kineticSymbol_succ P) (kineticEnergy_action P)
    (Froehlich.Gross.secondCutoffL2 α K Λ)
    (Froehlich.Gross.cutoffMomentumCoefficient α K hK Λ)
    (Froehlich.Gross.cutoff_momentum_ae α K hK Λ)
  rw [Froehlich.Gross.secondCutoff_sum] at h
  change (kineticEnergy P).fieldForm (cutoffL2 α Λ) + _ + _ =
    (kineticEnergy P).fieldForm (cutoffL2 α K)
  rw [h, ← (kineticEnergy P).fieldForm_add, ← (kineticEnergy P).fieldForm_add,
    Froehlich.Gross.cutoff_cancel α K hK hKΛ]

/-- Exact cancellation after removal of the ultraviolet cutoff. -/
theorem form_cancel (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    interaction α P + (kineticEnergy P).fieldForm (Froehlich.Gross.coefficientL2 α K hK) +
      (kineticEnergy P).momentumForm (Froehlich.Gross.momentumCoefficient α K hK) =
        cutoffInteraction α K P := by
  ext u v
  have hb := ((kineticEnergy P).fieldForm_coefficient_continuous u v).continuousAt.tendsto.comp
    (Froehlich.Gross.cutoffCoefficientL2_tendsto α K hK)
  have hg := ((kineticEnergy P).momentumForm_coefficient_continuous u v).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (fun j => Froehlich.Gross.cutoffMomentumCoefficient_tendsto α K hK j))
  have ht := ((cutoffInteraction_tendsto α P u v).add hb).add hg
  have hc : Tendsto (fun Λ => cutoffInteraction α Λ P u v +
      (kineticEnergy P).fieldForm (Froehlich.Gross.cutoffCoefficientL2 α K hK Λ) u v +
      (kineticEnergy P).momentumForm (Froehlich.Gross.cutoffMomentumCoefficient α K hK Λ) u v)
      atTop (𝓝 (cutoffInteraction α K P u v)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with Λ hΛ
    exact congrArg (fun q : MathPhys.Form (EnergySpace P) => q u v)
      (cutoff_form_cancel α K hK hΛ P).symm
  exact tendsto_nhds_unique ht hc

end Froehlich.Fiber.Gross
