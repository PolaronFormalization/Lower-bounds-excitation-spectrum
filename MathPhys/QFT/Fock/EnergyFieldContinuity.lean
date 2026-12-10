module

public import MathPhys.QFT.Fock.EnergyField
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Continuous dependence of energy-domain fields

On a fixed coordinate Hilbert space, the physical embedding and the
square-root number action determine the graph norm of the number domain.
Continuity of these two bounded maps implies operator-norm continuity of
the restricted creation, annihilation and skew-field maps. The comparison
estimates apply the usual number bounds to the difference of the physical
inputs, so no continuity of vectors in varying domains is assumed.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]

/-- The square-root number action as a bounded map on the energy coordinates. -/
def numberMap (d : KineticEnergy Q ι) : Q →L[ℂ] Space :=
  d.numberRoot.mkContinuous 1 (fun u => by
    simpa only [one_mul] using (d.numberRoot_norm_le u).trans (d.shiftedRoot_norm_le u))

@[simp] theorem numberMap_apply (d : KineticEnergy Q ι) (u : Q) :
    d.numberMap u = d.numberRoot u := rfl

theorem annihilationMap_sub_bound (d e : KineticEnergy Q ι) (f : OneParticleSpace) (u : Q) :
    ‖d.annihilationMap f u - e.annihilationMap f u‖ ≤
      ‖f‖ * ‖d.numberMap u - e.numberMap u‖ := by
  change ‖annihilationOnRoot f (d.numberInput u) - annihilationOnRoot f (e.numberInput u)‖ ≤
    ‖f‖ * ‖numberPower (1 / 2) (d.numberInput u) - numberPower (1 / 2) (e.numberInput u)‖
  have h := annihilationOnRoot_norm_le f (d.numberInput u - e.numberInput u)
  simpa only [map_sub, LinearPMap.map_sub] using h

theorem creationMap_sub_bound (d e : KineticEnergy Q ι) (f : OneParticleSpace) (u : Q) :
    ‖d.creationMap f u - e.creationMap f u‖ ≤
      ‖f‖ * (‖d.numberMap u - e.numberMap u‖ +
        ‖d.energy.embedding u - e.energy.embedding u‖) := by
  have h := creationOnRoot_norm_le f (d.numberInput u - e.numberInput u)
  have he := shiftedRoot_norm_sq_eq (d.numberInput u - e.numberInput u)
  have hN : numberPower (1 / 2) (d.numberInput u - e.numberInput u) =
      d.numberMap u - e.numberMap u := LinearPMap.map_sub _ _ _
  have hJ : ((d.numberInput u - e.numberInput u : NumberRoot) : Space) =
      d.energy.embedding u - e.energy.embedding u := by
    simp only [Submodule.coe_sub, d.numberInput_coe, e.numberInput_coe]
  have hC : creationOnRoot f (d.numberInput u - e.numberInput u) =
      d.creationMap f u - e.creationMap f u := map_sub _ _ _
  rw [hC] at h
  rw [hN, hJ] at he
  have hn : ‖shiftedNumberPower (1 / 2) (shiftedRootInput (d.numberInput u - e.numberInput u))‖ ≤
      ‖d.numberMap u - e.numberMap u‖ +
        ‖d.energy.embedding u - e.energy.embedding u‖ := by
    change ‖shiftedNumberPower (1 / 2) (shiftedRootInput (d.numberInput u - e.numberInput u))‖ ^ 2 =
      ‖d.numberMap u - e.numberMap u‖ ^ 2 +
        ‖d.energy.embedding u - e.energy.embedding u‖ ^ 2 at he
    nlinarith [norm_nonneg (d.numberMap u - e.numberMap u),
      norm_nonneg (d.energy.embedding u - e.energy.embedding u),
      norm_nonneg (shiftedNumberPower (1 / 2)
        (shiftedRootInput (d.numberInput u - e.numberInput u))),
      mul_nonneg (norm_nonneg (d.numberMap u - e.numberMap u))
        (norm_nonneg (d.energy.embedding u - e.energy.embedding u))]
  exact h.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg f))

theorem annihilationMap_sub_norm_le (d e : KineticEnergy Q ι) (f : OneParticleSpace) :
    ‖d.annihilationMap f - e.annihilationMap f‖ ≤ ‖f‖ * ‖d.numberMap - e.numberMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro u
  exact (d.annihilationMap_sub_bound e f u).trans
    ((mul_le_mul_of_nonneg_left ((d.numberMap - e.numberMap).le_opNorm u)
      (norm_nonneg f)).trans_eq (mul_assoc _ _ _).symm)

theorem creationMap_sub_norm_le (d e : KineticEnergy Q ι) (f : OneParticleSpace) :
    ‖d.creationMap f - e.creationMap f‖ ≤
      ‖f‖ * (‖d.numberMap - e.numberMap‖ + ‖d.energy.embedding - e.energy.embedding‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have h := add_le_add ((d.numberMap - e.numberMap).le_opNorm u)
    ((d.energy.embedding - e.energy.embedding).le_opNorm u)
  apply (d.creationMap_sub_bound e f u).trans
  convert mul_le_mul_of_nonneg_left h (norm_nonneg f) using 1; ring

variable {X : Type*} [TopologicalSpace X] (d : X → KineticEnergy Q ι)

theorem continuous_annihilationMap (hN : Continuous (fun x => (d x).numberMap))
    (f : OneParticleSpace) : Continuous (fun x => (d x).annihilationMap f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn : Tendsto (fun y => ‖(d y).numberMap - (d x).numberMap‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hN.continuousAt
  have hz : Tendsto (fun y => ‖f‖ * ‖(d y).numberMap - (d x).numberMap‖) (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hn
  exact squeeze_zero (fun y => norm_nonneg _)
    (fun y => (d y).annihilationMap_sub_norm_le (d x) f) hz

theorem continuous_creationMap (hJ : Continuous (fun x => (d x).energy.embedding))
    (hN : Continuous (fun x => (d x).numberMap)) (f : OneParticleSpace) :
    Continuous (fun x => (d x).creationMap f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn : Tendsto (fun y => ‖(d y).numberMap - (d x).numberMap‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hN.continuousAt
  have hj : Tendsto (fun y => ‖(d y).energy.embedding - (d x).energy.embedding‖)
      (𝓝 x) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hJ.continuousAt
  have hz : Tendsto (fun y => ‖f‖ * (‖(d y).numberMap - (d x).numberMap‖ +
      ‖(d y).energy.embedding - (d x).energy.embedding‖)) (𝓝 x) (𝓝 0) := by
    simpa only [zero_add, mul_zero] using tendsto_const_nhds.mul (hn.add hj)
  exact squeeze_zero (fun y => norm_nonneg _)
    (fun y => (d y).creationMap_sub_norm_le (d x) f) hz

theorem continuous_skewMap (hJ : Continuous (fun x => (d x).energy.embedding))
    (hN : Continuous (fun x => (d x).numberMap)) (f : OneParticleSpace) :
    Continuous (fun x => (d x).skewMap f) :=
  (continuous_creationMap d hJ hN f).sub (continuous_annihilationMap d hN f)

end Fock.KineticEnergy
