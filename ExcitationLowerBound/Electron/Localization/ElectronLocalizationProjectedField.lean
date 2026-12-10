import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedSupport
import StrongCoupling.Spatial.Interaction.GrossTransform.UltravioletForm

/-!
# Electron Localization Projected Field
-/

section

/-! The weighted-cube projection is transported only on the one-phonon
carrier. Gross's phase kernel uses the Fourier-side packet, while the
previously proved cube residual was expressed after the one-particle
physical Fourier inverse. These one-particle equalities transfer the same
rank and scalar norm estimate; no Fock Fourier transport is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The existing Fourier-side cutoff packet is literally the Gross phase
factor at coupling one. -/
theorem momentumCubeCutoffPacket_eq_phaseAt (Λ : ℝ) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) :
    momentumCubeCutoffPacket Λ hΛ x =
      phaseAt (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x := by
  apply Lp.ext
  filter_upwards [modulation_ae x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ),
    phaseAt_ae (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x] with k hm hp
  change (modulation x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)) k = _
  rw [hm, hp]
  change physicalPhase x k * SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ k =
    physicalPhase k x * SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ k
  rw [physicalPhase_comm]

/-- Fourier-side residual of the literal weighted-cell projection. -/
def momentumCubeFourierResidual (Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  momentumCubeCutoffPacket Λ hΛ x -
    momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)

/-- Exact one-particle Fourier transport of the previously proved physical
residual. -/
theorem momentumCubeFourierResidual_eq_fourier (Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) :
    momentumCubeFourierResidual Λ h hΛ y x =
      physicalFourierUnitary
        (momentumCubePhysicalPacket Λ hΛ x -
          momentumCubePhysicalProjection Λ h hΛ y
            (momentumCubePhysicalPacket Λ hΛ x)) := by
  rw [map_sub, momentumCubePhysicalProjection_fourier]
  change _ = physicalFourierUnitary (physicalFourierUnitary.symm _) -
    momentumCubeProjection Λ h hΛ y
      (physicalFourierUnitary (physicalFourierUnitary.symm _))
  simp only [physicalFourierUnitary.apply_symm_apply]
  rfl

/-- The Fourier-side projection residual has exactly the accepted scalar
norm bound, transported from the physical one-particle estimate. -/
theorem momentumCubeFourierResidual_norm_le
    (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y x : Spatial.EuclideanSpace3) :
    ‖momentumCubeFourierResidual Λ h hΛ y x‖ ≤
      momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ := by
  rw [momentumCubeFourierResidual_eq_fourier]
  rw [physicalFourierUnitary.norm_map]
  exact momentumCubePhysicalProjection_error_le Λ h hΛ hh x y

/-- The same Fourier-side projection has the manuscript rank bound. -/
theorem momentumCubeFourierProjection_rank_le
    (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y : Spatial.EuclideanSpace3) :
    (Module.finrank ℂ (momentumCubeProjection Λ h hΛ y).range : ℝ) ≤
      (2 * Λ / h + 3) ^ 3 := by
  unfold momentumCubeProjection
  rw [Submodule.range_starProjection]
  exact momentumCubeSpan_finrank_le Λ h hΛ hh y

/-- Localized Fourier-side residual profile, with the original physical
residual transported by the one-particle Fourier unitary only. -/
def momentumCubeFourierLocalizedResidual
    (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  physicalFourierUnitary (momentumCubeLocalizedResidual Λ h L hΛ y x)

theorem momentumCubeFourierLocalizedResidual_eq_indicator
    (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) :
    momentumCubeFourierLocalizedResidual Λ h L hΛ y x =
      (Metric.closedBall y L).indicator
        (momentumCubeFourierResidual Λ h hΛ y) x := by
  by_cases hx : x ∈ Metric.closedBall y L
  · simp only [momentumCubeFourierLocalizedResidual,
      momentumCubeLocalizedResidual, indicator_of_mem hx]
    exact (momentumCubeFourierResidual_eq_fourier Λ h hΛ y x).symm
  · simp only [momentumCubeFourierLocalizedResidual,
      momentumCubeLocalizedResidual, indicator_of_notMem hx, map_zero]

/-- The actual Fourier-side residual kernel for the Gross phase field. -/
def momentumCubeFourierResidualKernel
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) : BosonKernel ElectronL2 :=
  fiberKernel
    (momentumCubeFourierLocalizedResidual Λ h L hΛ y)
    (physicalFourierUnitary.continuous.comp_aestronglyMeasurable
      (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y))
    (Eventually.of_forall (fun x => by
      rw [momentumCubeFourierLocalizedResidual, physicalFourierUnitary.norm_map]
      exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y x))

/-- The representation-correct residual kernel has the same norm bound
as the accepted physical residual kernel. -/
theorem momentumCubeFourierResidualKernel_norm_le
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) :
    ‖momentumCubeFourierResidualKernel Λ h L hΛ hh hL y‖ ≤
      momentumCubeLocalizedErrorBound Λ h L := by
  exact fiberKernel_norm _ _
    (momentumCubeLocalizedErrorBound_nonneg Λ h L hh.le hL) _

end Spatial.Analysis

end
end

section

/-! Literal Fourier-side projected packet and its physical Fock field kernel.
The packet is the existing rank-controlled weighted-cube projection applied
to the Gross phase factor, on the same one-boson carrier. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal Fourier-side P_y v_(≤Λ,x) packet. -/
def momentumCubeFourierProjectedPacket
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)

theorem momentumCubeFourierProjectedPacket_continuous
    (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) :
    Continuous (momentumCubeFourierProjectedPacket Λ h hΛ y) := by
  have hc : Continuous (momentumCubeCutoffPacket Λ hΛ) :=
    (phaseAt_continuous (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)).congr
      (fun x => (momentumCubeCutoffPacket_eq_phaseAt Λ hΛ x).symm)
  exact (momentumCubeProjection Λ h hΛ y).continuous.comp hc

theorem momentumCubeFourierProjectedPacket_norm_le
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) :
    ‖momentumCubeFourierProjectedPacket Λ h hΛ y x‖ ≤
      ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ := by
  calc
    _ ≤ ‖momentumCubeCutoffPacket Λ hΛ x‖ := by
      change ‖(momentumCubeSpan Λ h hΛ y).starProjection
        (momentumCubeCutoffPacket Λ hΛ x)‖ ≤ _
      exact (momentumCubeSpan Λ h hΛ y).norm_starProjection_apply_le _
    _ = _ := by
      rw [momentumCubeCutoffPacket_eq_phaseAt]
      exact phaseAt_norm _ _

/-- Actual BosonKernel for the projected finite-mode field on the original
Fourier-side phonon carrier. -/
def momentumCubeFourierProjectedKernel
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) : BosonKernel ElectronL2 :=
  fiberKernel
    (momentumCubeFourierProjectedPacket Λ h hΛ y)
    (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
    (Eventually.of_forall
      (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y))

theorem momentumCubeFourierProjectedKernel_norm_le
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    ‖momentumCubeFourierProjectedKernel Λ h hΛ y‖ ≤
      ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ := by
  exact fiberKernel_norm _ _ (norm_nonneg _) _

/-- On the localization ball, the literal projected packet plus the
representation-correct residual is exactly the original Gross phase packet. -/
theorem momentumCubeFourierProjectedPacket_add_residual
    (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3)
    (hx : x ∈ Metric.closedBall y L) :
    momentumCubeFourierProjectedPacket Λ h hΛ y x +
      momentumCubeFourierLocalizedResidual Λ h L hΛ y x =
      phaseAt (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x := by
  rw [momentumCubeFourierLocalizedResidual_eq_indicator,
    Set.indicator_of_mem hx]
  change momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x) +
    (momentumCubeCutoffPacket Λ hΛ x -
      momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)) = _
  rw [← momentumCubeCutoffPacket_eq_phaseAt]
  abel

end Spatial.Analysis

end
end

section

/-! The actual Gross cutoff field splits into literal projected and
representation-correct residual fields on localized original-space states.
This uses fiberwise field classes on the same Fock carrier. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The projected field output assembled from the actual fiberwise
annihilation and creation classes on the Fourier-side phonon carrier. -/
def projectedFieldOutput
    (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3)
    (R : FiberPhysicalRoot) : ElectronPhononSpace :=
  let F := momentumCubeFourierProjectedPacket Λ h hΛ y
  let hF := (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
  let hM := Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)
  fiberAnnihilatorClass F hF hM R + fiberCreatorClass F hF hM R

/-- The representation-correct residual field output on the same original
Fock carrier. -/
def residualFieldOutput
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) : ElectronPhononSpace :=
  let F := momentumCubeFourierLocalizedResidual Λ h L hΛ y
  let hF := physicalFourierUnitary.continuous.comp_aestronglyMeasurable
    (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
  let hM := Eventually.of_forall (fun x => by
    change ‖physicalFourierUnitary
      (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
    rw [physicalFourierUnitary.norm_map]
    exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y x)
  fiberAnnihilatorClass F hF hM R + fiberCreatorClass F hF hM R

/-- On a localized original free-form state, the cutoff Gross field output
is exactly the sum of the literal projected packet field and the correct
Fourier-side residual field. -/
theorem electronLocalization_projectedField_split
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    grossFormFieldMap (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)
      (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) =
      projectedFieldOutput Λ h hΛ y
        (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) +
      residualFieldOutput Λ h L hΛ hh hL.le y
        (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) := by
  let f := SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let R := grossFormRootMap uy
  let Fp := momentumCubeFourierProjectedPacket Λ h hΛ y
  let Fr := momentumCubeFourierLocalizedResidual Λ h L hΛ y
  let hpF : AEStronglyMeasurable Fp (volume : Measure Spatial.EuclideanSpace3) :=
    (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
  let hrF : AEStronglyMeasurable Fr (volume : Measure Spatial.EuclideanSpace3) :=
    physicalFourierUnitary.continuous.comp_aestronglyMeasurable
      (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
  let hpM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖Fp x‖ ≤ ‖f‖ :=
    Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)
  let hrM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖Fr x‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
    Eventually.of_forall (fun x => by
    change ‖physicalFourierUnitary
      (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
    rw [physicalFourierUnitary.norm_map]
    exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL.le y x)
  let hfM := commutatorPhase_norm_bound f
  have hc (v : FiberPhysicalRoot) :
      commutatorPhaseCreatorMap f v =
        fiberCreatorClass (phaseAt f) (phaseAt_continuous f).aestronglyMeasurable hfM v := by
    unfold commutatorPhaseCreatorMap
    rw [← commutatorPhase_kernel]
    change fiberGeneralizedCreator (fiberKernel (phaseAt f)
      (phaseAt_continuous f).aestronglyMeasurable hfM) v = _
    exact fiberCreation_identification_root _ _ _ v
  have ha (v : FiberPhysicalRoot) :
      commutatorPhaseAnnihilatorMap f v =
        fiberAnnihilatorClass (phaseAt f) (phaseAt_continuous f).aestronglyMeasurable hfM v := by
    unfold commutatorPhaseAnnihilatorMap
    rw [← commutatorPhase_kernel]
    change fiberGeneralizedAnnihilatorMap (fiberKernel (phaseAt f)
      (phaseAt_continuous f).aestronglyMeasurable hfM) v = _
    exact fiberAnnihilationMap_identification_root _ _ _ v
  have hfull : grossFormFieldMap f R =
      fiberAnnihilatorClass (phaseAt f) (phaseAt_continuous f).aestronglyMeasurable hfM R +
      fiberCreatorClass (phaseAt f) (phaseAt_continuous f).aestronglyMeasurable hfM R := by
    change commutatorPhaseAnnihilatorMap f R + commutatorPhaseCreatorMap f R = _
    rw [ha, hc]
  rw [hfull]
  apply Lp.ext
  filter_upwards [
    fiberAnnihilatorClass_ae (phaseAt f) (phaseAt_continuous f).aestronglyMeasurable hfM R,
    fiberCreatorClass_ae (phaseAt f) (phaseAt_continuous f).aestronglyMeasurable hfM R,
    fiberAnnihilatorClass_ae Fp hpF hpM R,
    fiberCreatorClass_ae Fp hpF hpM R,
    fiberAnnihilatorClass_ae Fr hrF hrM R,
    fiberCreatorClass_ae Fr hrF hrM R,
    electronLocalization_rootRepresentative_zero_outside_ball L hL y u hy,
    Lp.coeFn_add (fiberAnnihilatorClass (phaseAt f)
      (phaseAt_continuous f).aestronglyMeasurable hfM R)
      (fiberCreatorClass (phaseAt f)
        (phaseAt_continuous f).aestronglyMeasurable hfM R),
    Lp.coeFn_add (fiberAnnihilatorClass Fp hpF hpM R)
      (fiberCreatorClass Fp hpF hpM R),
    Lp.coeFn_add (fiberAnnihilatorClass Fr hrF hrM R)
      (fiberCreatorClass Fr hrF hrM R),
    Lp.coeFn_add (projectedFieldOutput Λ h hΛ y R)
      (residualFieldOutput Λ h L hΛ hh hL.le y R)]
      with x haf hcf hap hcp har hcr hzero hfullAdd hpAdd hrAdd houtAdd
  rw [hfullAdd, houtAdd]
  change (fiberAnnihilatorClass (phaseAt f)
      (phaseAt_continuous f).aestronglyMeasurable hfM R) x +
      (fiberCreatorClass (phaseAt f)
        (phaseAt_continuous f).aestronglyMeasurable hfM R) x =
    (fiberAnnihilatorClass Fp hpF hpM R + fiberCreatorClass Fp hpF hpM R) x +
      (fiberAnnihilatorClass Fr hrF hrM R + fiberCreatorClass Fr hrF hrM R) x
  rw [hpAdd, hrAdd]
  simp only [Pi.add_apply]
  rw [haf, hcf, hap, hcp, har, hcr]
  let r := fiberRootRepresentative R x
  by_cases hx : x ∈ Metric.closedBall y L
  · have hpacket := momentumCubeFourierProjectedPacket_add_residual Λ h L hΛ y x hx
    change fiberOrdinaryAnnihilator (phaseAt f x) r +
        fiberOrdinaryCreator (phaseAt f x) r =
      (fiberOrdinaryAnnihilator (Fp x) r + fiberOrdinaryCreator (Fp x) r) +
      (fiberOrdinaryAnnihilator (Fr x) r + fiberOrdinaryCreator (Fr x) r)
    rw [← hpacket, fiberOrdinaryAnnihilator_add_kernel,
      fiberOrdinaryCreator_add_kernel]
    abel
  · have hz : r = 0 := hzero hx
    change fiberOrdinaryAnnihilator (phaseAt f x) r +
        fiberOrdinaryCreator (phaseAt f x) r =
      (fiberOrdinaryAnnihilator (Fp x) r + fiberOrdinaryCreator (Fp x) r) +
      (fiberOrdinaryAnnihilator (Fr x) r + fiberOrdinaryCreator (Fr x) r)
    rw [hz]
    have hcz (g : OneBoson) : fiberOrdinaryCreator g (0 : FiberRootDomain) = 0 := by
      simpa only [zero_smul] using
        (fiberOrdinaryCreator_smul_vector g (0 : ℂ) (0 : FiberRootDomain))
    have haz (g : OneBoson) : fiberOrdinaryAnnihilator g (0 : FiberRootDomain) = 0 := by
      simpa only [zero_smul] using
        (fiberOrdinaryAnnihilator_smul_vector g (0 : ℂ) (0 : FiberRootDomain))
    rw [haz, hcz, haz, hcz, haz, hcz]
    abel

end Spatial.Analysis

end
end
