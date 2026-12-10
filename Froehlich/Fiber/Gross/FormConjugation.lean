module

public import Froehlich.Fiber.Gross.Transform
public import Froehlich.Fiber.Gross.Cancellation
public import Froehlich.Gross.EnergyLimit
public import MathPhys.QFT.Fock.WeylEnergy

/-!
# Identification of the Gross-transformed fiber form

The fixed infinite-cutoff Weyl displacement transforms every ordinary
cutoff interaction. Passing to the proved ultraviolet limit identifies
the transformed singular interaction and its scalar. The cancellation
identity then gives the explicit dressed form on the whole energy space.
-/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal Topology InnerProductSpace

namespace Froehlich.Fiber.Gross

theorem interaction_weyl (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum)
    (u v : EnergySpace P) :
    interaction α P (energyEquiv α K hK P u) (energyEquiv α K hK P v) =
      interaction α P u v +
        ((Froehlich.Gross.energyShift α K - ‖Froehlich.Gross.coefficientL2 α K hK‖ ^ 2 : ℝ) : ℂ) *
          ⟪energyEmbedding P u, energyEmbedding P v⟫_ℂ := by
  let b := Froehlich.Gross.coefficientL2 α K hK
  have hr : Tendsto (fun Λ => 2 * (⟪cutoffL2 α Λ, b⟫_ℂ).re) atTop
      (𝓝 (Froehlich.Gross.energyShift α K - ‖b‖ ^ 2)) := by
    have h := (Froehlich.Gross.fixedDressingEnergy_tendsto α K hK).sub_const (‖b‖ ^ 2)
    apply h.congr'
    filter_upwards [] with Λ
    have hi : (⟪b, cutoffL2 α Λ⟫_ℂ).re = (⟪cutoffL2 α Λ, b⟫_ℂ).re := by
      rw [← inner_conj_symm (cutoffL2 α Λ) b]
      rfl
    change ‖b‖ ^ 2 + 2 * (⟪b, cutoffL2 α Λ⟫_ℂ).re - ‖b‖ ^ 2 = _
    rw [hi]
    ring
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const
    (⟪energyEmbedding P u, energyEmbedding P v⟫_ℂ)
  have hout := (cutoffInteraction_tendsto α P u v).add hc
  have hin := cutoffInteraction_tendsto α P (energyEquiv α K hK P u) (energyEquiv α K hK P v)
  have he (Λ : ℝ) : cutoffInteraction α Λ P (energyEquiv α K hK P u) (energyEquiv α K hK P v) =
      cutoffInteraction α Λ P u v + ((2 * (⟪cutoffL2 α Λ, b⟫_ℂ).re : ℝ) : ℂ) *
        ⟪energyEmbedding P u, energyEmbedding P v⟫_ℂ :=
    (kineticEnergy P).fieldForm_weyl (energyEquiv α K hK P).toLinearMap b
      (energyEquiv_embedding α K hK P) (cutoffL2 α Λ) u v
  simp_rw [he] at hin
  exact tendsto_nhds_unique hin hout

/-- The whole physical form is transformed into the explicit dressed form. -/
theorem form_weyl (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) (u v : EnergySpace P) :
    (Froehlich.Fiber.form α P).form (energyEquiv α K hK P u) (energyEquiv α K hK P v) =
      (kineticEnergy P).dressingForm (cutoffL2 α K)
        (Froehlich.Gross.momentumCoefficient α K hK) (Froehlich.Gross.energyShift α K) u v := by
  have hf := (kineticEnergy P).energy_weyl (energyEquiv α K hK P).toLinearMap
    (Froehlich.Gross.coefficientL2 α K hK) (energyEquiv_embedding α K hK P)
    (Froehlich.Gross.momentumCoefficient α K hK) (energyEquiv_kinetic α K hK P)
  have hfree := congrArg (fun q : MathPhys.Form (EnergySpace P) => q u v) hf
  have hc := congrArg (fun q : MathPhys.Form (EnergySpace P) => q u v) (form_cancel α K hK P)
  change freeForm P (energyEquiv α K hK P u) (energyEquiv α K hK P v) =
    (kineticEnergy P).dressingForm (Froehlich.Gross.coefficientL2 α K hK)
      (Froehlich.Gross.momentumCoefficient α K hK) (‖Froehlich.Gross.coefficientL2 α K hK‖ ^ 2) u v +
      (kineticEnergy P).momentumForm (Froehlich.Gross.momentumCoefficient α K hK) u v at hfree
  rw [Froehlich.Fiber.form_apply, hfree, interaction_weyl,
    Fock.KineticEnergy.dressingForm_apply, Fock.KineticEnergy.dressingForm_apply,
    Complex.ofReal_sub]
  change interaction α P u v +
    (kineticEnergy P).fieldForm (Froehlich.Gross.coefficientL2 α K hK) u v +
    (kineticEnergy P).momentumForm (Froehlich.Gross.momentumCoefficient α K hK) u v =
    (kineticEnergy P).fieldForm (cutoffL2 α K) u v at hc
  change (freeForm P u v + _ + _ + _) + _ + (_ + _) = _
  rw [show (kineticEnergy P).energy.embedding = energyEmbedding P from rfl,
    show (kineticEnergy P).energy.form = freeForm P from rfl]
  linear_combination hc

end Froehlich.Fiber.Gross
