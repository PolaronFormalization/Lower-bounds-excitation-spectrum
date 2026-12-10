module

public import Froehlich.Full.Position.Approximation
public import MathPhys.Analysis.Forms.Representation

/-!
# The physical full-space Fröhlich form

The singular interaction is defined as the operator-norm limit of the
independent physical position-space ultraviolet cutoff forms. Completeness
constructs this limit; its uniform relative bound gives a closed total
form on the physical free-energy domain.

Only after that construction is the limit identified with the integrated
fiber interaction under LLP, by uniqueness of the cutoff pairing limit.
Thus the physical form and the fiber form have separate definitions, and
their equivalence is a proved mathematical statement.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology NNReal

namespace Froehlich.Full.Position

/-- The singular physical interaction, constructed as the bounded ultraviolet limit. -/
def interaction (α : ℝ≥0) : MathPhys.Form ParticleField.EnergySpace :=
  (cutoffApproximation α).limit.toForm

theorem interaction_hermitian (α : ℝ≥0) : (interaction α).IsHermitian :=
  (cutoffApproximation α).limit_hermitian

/-- The physical cutoff pairings converge to the independently constructed limit. -/
theorem cutoffInteraction_tendsto (α : ℝ≥0) (u v : ParticleField.EnergySpace) :
    Tendsto (fun Λ : ℝ => cutoffInteraction α Λ u v) atTop (𝓝 (interaction α u v)) :=
  (cutoffApproximation α).pairing_tendsto u v

/-- The common physical relative bound passes to the ultraviolet limit. -/
theorem interaction_relative_bound (α : ℝ≥0) (u : ParticleField.EnergySpace) :
    ‖interaction α u u‖ ≤ (1 / 2 : ℝ) * ParticleField.freeForm.diagonal u +
      Interaction.remainder α * ‖ParticleField.energyEmbedding u‖ ^ 2 :=
  (cutoffApproximation α).limit_diagonal_bound
    (fun w => (1 / 2 : ℝ) * ParticleField.freeForm.diagonal w +
      Interaction.remainder α * ‖ParticleField.energyEmbedding w‖ ^ 2)
    (cutoffInteraction_relative_bound α) u

/-- LLP identifies the independently constructed physical limit with the fiber limit. -/
theorem interaction_llp (α : ℝ≥0) (u v : ParticleField.EnergySpace) :
    interaction α u v = DirectIntegral.interaction α (Decomposition.energyLLP u) (Decomposition.energyLLP v) := by
  apply tendsto_nhds_unique (cutoffInteraction_tendsto α u v)
  simpa only [Decomposition.cutoffInteraction_llp] using
    DirectIntegral.cutoffInteraction_tendsto α (Decomposition.energyLLP u) (Decomposition.energyLLP v)

/-- The ultraviolet error is controlled in the independent physical energy norm. -/
theorem interaction_sub_cutoff_bound (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) (u v : ParticleField.EnergySpace) :
    ‖interaction α u v - cutoffInteraction α Λ u v‖ ≤
      Interaction.tailError α Λ * ‖u‖ * ‖v‖ := by
  rw [interaction_llp, Decomposition.cutoffInteraction_llp]
  simpa only [LinearIsometryEquiv.norm_map] using
    DirectIntegral.interaction_sub_cutoff_bound α Λ hΛ (Decomposition.energyLLP u) (Decomposition.energyLLP v)

/-- The closed semibounded physical Fröhlich form on the free-energy domain. -/
def form (α : ℝ≥0) : MathPhys.CoerciveForm ParticleField.EnergySpace ParticleField.Space :=
  ParticleField.freeEnergyForm.perturb (interaction α) (interaction_hermitian α)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (Interaction.remainder_nonneg α) (interaction_relative_bound α)

/-- The physical cutoff total form, defined from the actual position-dependent field. -/
def cutoffForm (α : ℝ≥0) (Λ : ℝ) :
    MathPhys.CoerciveForm ParticleField.EnergySpace ParticleField.Space :=
  ParticleField.freeEnergyForm.perturb (cutoffInteraction α Λ)
    (cutoffInteraction_hermitian α Λ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (Interaction.remainder_nonneg α)
    (cutoffInteraction_relative_bound α Λ)

@[simp] theorem form_embedding (α : ℝ≥0) :
    (form α).embedding = ParticleField.energyEmbedding := rfl

@[simp] theorem cutoffForm_embedding (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).embedding = ParticleField.energyEmbedding := rfl

@[simp] theorem form_apply (α : ℝ≥0) (u v : ParticleField.EnergySpace) :
    (form α).form u v = ParticleField.freeForm u v + interaction α u v := rfl

@[simp] theorem cutoffForm_apply (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    (cutoffForm α Λ).form u v = ParticleField.freeForm u v + cutoffInteraction α Λ u v := rfl

theorem cutoffForm_tendsto (α : ℝ≥0) (u v : ParticleField.EnergySpace) :
    Tendsto (fun Λ : ℝ => (cutoffForm α Λ).form u v) atTop (𝓝 ((form α).form u v)) :=
  tendsto_const_nhds.add (cutoffInteraction_tendsto α u v)

@[simp] theorem form_shift (α : ℝ≥0) :
    (form α).shift = Interaction.remainder α + 1 := rfl

@[simp] theorem cutoffForm_shift (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).shift = Interaction.remainder α + 1 := rfl

/-- The physical singular form retains exactly the physical free form domain. -/
theorem form_domain (α : ℝ≥0) :
    (form α).domain = ParticleField.freeEnergyForm.toCoerciveForm.domain := rfl

theorem cutoffForm_domain (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).domain = ParticleField.freeEnergyForm.toCoerciveForm.domain := rfl

/-- Full singular form equality under the independently proved energy LLP unitary. -/
theorem form_llp (α : ℝ≥0) (u v : ParticleField.EnergySpace) :
    (form α).form u v = (DirectIntegral.form α).form (Decomposition.energyLLP u) (Decomposition.energyLLP v) := by
  rw [form_apply, interaction_llp, ← Decomposition.energyLLP_freeForm]
  change DirectIntegral.freeForm (Decomposition.energyLLP u) (Decomposition.energyLLP v) +
    ((DirectIntegral.form α).form (Decomposition.energyLLP u) (Decomposition.energyLLP v) -
      DirectIntegral.freeForm (Decomposition.energyLLP u) (Decomposition.energyLLP v)) = _
  ring

/-- Exact equality of physical and integrated cutoff forms under LLP. -/
theorem cutoffForm_llp (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    (cutoffForm α Λ).form u v = (DirectIntegral.cutoffForm α Λ).form (Decomposition.energyLLP u) (Decomposition.energyLLP v) := by
  rw [cutoffForm_apply, Decomposition.cutoffInteraction_llp, ← Decomposition.energyLLP_freeForm]
  change DirectIntegral.freeForm (Decomposition.energyLLP u) (Decomposition.energyLLP v) +
    ((DirectIntegral.cutoffForm α Λ).form (Decomposition.energyLLP u) (Decomposition.energyLLP v) -
      DirectIntegral.freeForm (Decomposition.energyLLP u) (Decomposition.energyLLP v)) = _
  ring

end Froehlich.Full.Position
