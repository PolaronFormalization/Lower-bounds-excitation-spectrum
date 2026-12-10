module

public import StrongCoupling.Analysis.EnergyScaling
public import StrongCoupling.Fock.Dilation
public import StrongCoupling.Hamiltonian.Scaling
public import Froehlich.Coupling.Position
public import MathPhys.Analysis.Measure.UnitaryFamily

/-!
# The full Fröhlich Hamiltonian in strong-coupling units

The electron variable is a position and the phonon variables are momenta.
Their dilations thus use reciprocal length scales. The full closed form and
operator are obtained from the signed position Hamiltonian in PolaronLibrary.
-/

@[expose] public section

noncomputable section

open MeasureTheory MathPhys
open scoped InnerProductSpace

namespace StrongCoupling.Hamiltonian

variable (α : ℝ) (hα : 0 < α)

/-- The phonon unitary acting on the values of Fock-valued wave functions. -/
def pointwiseDilation : ParticleField.Space ≃ₗᵢ[ℂ] ParticleField.Space :=
  L2.unitaryFamily (fun _ => Fock.dilation α hα) (fun _ => continuous_const)

theorem pointwiseDilation_ae (u : ParticleField.Space) :
    pointwiseDilation α hα u =ᵐ[volume] fun x => Fock.dilation α hα (u x) :=
  L2.unitaryFamily_ae (fun _ => Fock.dilation α hα) (fun _ => continuous_const) u

/-- Joint position and phonon dilation. -/
def fullDilation : ParticleField.Space ≃ₗᵢ[ℂ] ParticleField.Space :=
  (L2.dilation α hα).trans (pointwiseDilation α hα)

theorem fullDilation_ae (u : ParticleField.Space) :
    fullDilation α hα u =ᵐ[volume] fun x =>
      ((α ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) • Fock.dilation α hα (u (α⁻¹ • x)) := by
  change pointwiseDilation α hα (L2.dilation α hα u) =ᵐ[volume] _
  filter_upwards [pointwiseDilation_ae α hα (L2.dilation α hα u), L2.dilation_ae α hα u]
    with x hx hd
  rw [hx, hd, map_smul]
  simp [L2.dilationAmplitude, Fock.Momentum]

/-- The scaled Hamiltonian on the full particle-field space. -/
def full : ParticleField.Space →ₗ.[ℂ] ParticleField.Space :=
  ((α⁻¹ ^ 2 : ℝ) : ℂ) •
    (Froehlich.Signed.Full.Position.hamiltonian (signedCoupling α)).unitaryConj
      (fullDilation α hα)

/-- The corresponding closed form, with the physical embedding also dilated. -/
def fullForm : CoerciveForm ParticleField.EnergySpace ParticleField.Space :=
  scaleEnergy ((Froehlich.Signed.Full.Position.form (signedCoupling α)).unitaryTransport
    (fullDilation α hα)) (α⁻¹ ^ 2) (by positivity)

theorem fullForm_embedding (u : ParticleField.EnergySpace) :
    (fullForm α hα).embedding u = fullDilation α hα (ParticleField.energyEmbedding u) := rfl

theorem fullForm_apply (u v : ParticleField.EnergySpace) :
    (fullForm α hα).form u v = ((α⁻¹ ^ 2 : ℝ) : ℂ) *
      (ParticleField.freeForm u v +
        Froehlich.Signed.Full.Position.interaction (signedCoupling α) u v) := rfl

theorem fullForm_domain :
    (fullForm α hα).domain =
      ParticleField.freeEnergyForm.toCoerciveForm.domain.map (fullDilation α hα).toLinearMap := by
  rw [fullForm, scaleEnergy_domain, CoerciveForm.unitaryTransport_domain,
    Froehlich.Signed.Full.Position.form_domain]

theorem fullForm_operator : (fullForm α hα).associatedOperator = full α hα := by
  rw [fullForm, scaleEnergy_operator, CoerciveForm.associatedOperator_unitaryTransport]
  rfl

theorem full_isSelfAdjoint : IsSelfAdjoint (full α hα) := by
  rw [← fullForm_operator]
  exact (fullForm α hα).associatedOperator_isSelfAdjoint

theorem full_isClosed : (full α hα).IsClosed := by
  rw [← fullForm_operator]
  exact (fullForm α hα).associatedOperator_isClosed

theorem full_domain :
    (full α hα).domain =
      (Froehlich.Signed.Full.Position.hamiltonian (signedCoupling α)).domain.map
        (fullDilation α hα).toLinearMap := by
  rw [full, LinearPMap.smul_domain, LinearPMap.unitaryConj_domain]

/-- A graph test valid for both the full Hamiltonian and its fibers. -/
theorem scaled_graph_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) {a : ℂ} (ha : a ≠ 0) (x y : H) :
    (x, y) ∈ (a • A.unitaryConj U).graph ↔
      (U.symm x, a⁻¹ • U.symm y) ∈ A.graph := by
  rw [← map_smul, ← LinearPMap.unitaryConj_graph_iff A U (x, a⁻¹ • y),
    LinearPMap.smul_graph]
  constructor
  · rintro ⟨⟨u, v⟩, huv, he⟩
    change (u, a • v) = (x, y) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rwa [inv_smul_smul₀ ha]
  · exact fun h => ⟨(x, a⁻¹ • y), h, Prod.ext rfl (smul_inv_smul₀ ha y)⟩

theorem full_graph_iff (x y : ParticleField.Space) :
    (x, y) ∈ (full α hα).graph ↔
      ((fullDilation α hα).symm x, ((α ^ 2 : ℝ) : ℂ) • (fullDilation α hα).symm y) ∈
        (Froehlich.Signed.Full.Position.hamiltonian (signedCoupling α)).graph := by
  rw [full, scaled_graph_iff _ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
  simp only [Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, inv_inv]

theorem full_lower_bound (u : (full α hα).domain) :
    -(α⁻¹ ^ 2 * (Froehlich.Interaction.remainder (Froehlich.coupling (signedCoupling α)) + 1)) *
      ‖(u : ParticleField.Space)‖ ^ 2 ≤
        (⟪(u : ParticleField.Space), full α hα u⟫_ℂ).re := by
  revert u
  rw [← fullForm_operator]
  exact (fullForm α hα).associatedOperator_lower_bound

end StrongCoupling.Hamiltonian
