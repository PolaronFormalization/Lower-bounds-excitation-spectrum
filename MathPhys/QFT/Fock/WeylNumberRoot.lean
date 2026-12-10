module

public import MathPhys.QFT.Fock.WeylRootBounds
public import MathPhys.QFT.Fock.NumberCoordinates
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Weyl invariance of the entire number-root domain

The sharp number-energy bound on the number operator domain extends
from the dense exponential core in complete number-form coordinates.
Closedness identifies the extension with the actual maximal square-root
number operator. Thus Weyl displacement preserves `D(N¹ᐟ²)` exactly,
with `‖N¹ᐟ²W(f)u‖≤‖N¹ᐟ²u‖+‖f‖‖u‖` on the whole domain.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace Fock

def weylRootCoreInput (f : OneParticleSpace) : numberRootCore →ₗ[ℂ] NumberRoot where
  toFun u := numberRootInput (weylNumberInput f
    ⟨numberEmbedding (u : Space), numberRootCore_mem_number u⟩)
  map_add' u v := by
    apply Subtype.ext
    simp only [Submodule.coe_add, numberRootInput_coe, weylNumberInput_coe]
    change weyl f (numberEmbedding ((u : Space) + (v : Space))) =
      weyl f (numberEmbedding u) + weyl f (numberEmbedding v)
    rw [map_add, map_add]
  map_smul' c u := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply, numberRootInput_coe, weylNumberInput_coe]
    change weyl f (numberEmbedding (c • (u : Space))) = c • weyl f (numberEmbedding u)
    rw [map_smul, map_smul]

@[simp] theorem weylRootCoreInput_coe (f : OneParticleSpace) (u : numberRootCore) :
    (weylRootCoreInput f u : Space) = weyl f (numberEmbedding u) :=
  (numberRootInput_coe _).trans (weylNumberInput_coe _ _)

def weylRootCoreAction (f : OneParticleSpace) : numberRootCore →ₗ[ℂ] Space :=
  (numberPower (1 / 2)).toFun.comp (weylRootCoreInput f)

theorem weylRootCoreAction_bound (f : OneParticleSpace) (u : numberRootCore) :
    ‖weylRootCoreAction f u‖ ≤ ‖numberRootMap u‖ + ‖f‖ * ‖numberEmbedding u‖ := by
  have h := weyl_numberRoot_bound_on_number f
    ⟨numberEmbedding (u : Space), numberRootCore_mem_number u⟩
  have he : numberRootInput ⟨numberEmbedding (u : Space), numberRootCore_mem_number u⟩ =
      numberInput u := Subtype.ext (numberRootInput_coe _)
  rw [he] at h
  exact h

theorem weylRootCoreAction_norm (f : OneParticleSpace) (u : numberRootCore) :
    ‖weylRootCoreAction f u‖ ≤ (1 + ‖f‖) * ‖(u : Space)‖ := by
  calc
    _ ≤ ‖numberRootMap u‖ + ‖f‖ * ‖numberEmbedding u‖ := weylRootCoreAction_bound f u
    _ ≤ ‖(u : Space)‖ + ‖f‖ * ‖(u : Space)‖ := add_le_add (numberRootMap_bound u)
      (mul_le_mul_of_nonneg_left (numberEmbedding_norm_le u) (norm_nonneg _))
    _ = _ := by ring

/-- Bounded extension of the displaced number-root action in complete form coordinates. -/
def weylRootAction (f : OneParticleSpace) : Space →L[ℂ] Space :=
  (weylRootCoreAction f).extendOfNorm numberRootCore.subtype

theorem weylRootAction_core (f : OneParticleSpace) (u : numberRootCore) :
    weylRootAction f (u : Space) = weylRootCoreAction f u :=
  LinearMap.extendOfNorm_eq numberRootCore_subtype_dense ⟨1 + ‖f‖, weylRootCoreAction_norm f⟩ u

theorem weylRootAction_graph (f : OneParticleSpace) (u : Space) :
    (weyl f (numberEmbedding u), weylRootAction f u) ∈ (numberPower (1 / 2)).graph := by
  let U := (weyl f : Space →L[ℂ] Space).comp numberEmbedding
  let K := (numberPower (1 / 2)).graph.comap (U.prod (weylRootAction f)).toLinearMap
  have hle : numberRootCore ≤ K := by
    intro x hx
    change (weyl f (numberEmbedding x), weylRootAction f x) ∈ (numberPower (1 / 2)).graph
    rw [weylRootAction_core f ⟨x, hx⟩]
    have h := (numberPower (1 / 2)).mem_graph (weylRootCoreInput f ⟨x, hx⟩)
    rw [weylRootCoreInput_coe] at h
    exact h
  have hc : IsClosed (K : Set Space) :=
    (lp.diagonal_isClosed Sector (fun n => (n : ℝ) ^ (1 / 2 : ℝ))).preimage
      (U.prod (weylRootAction f)).continuous
  have hd : Dense (K : Set Space) := numberRootCore_dense.mono hle
  have he : (K : Set Space) = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  exact (Set.eq_univ_iff_forall.mp he) u

theorem weylRootAction_bound (f : OneParticleSpace) (u : Space) :
    ‖weylRootAction f u‖ ≤ ‖numberRootMap u‖ + ‖f‖ * ‖numberEmbedding u‖ := by
  let S : Set Space := {x | ‖weylRootAction f x‖ ≤ ‖numberRootMap x‖ + ‖f‖ * ‖numberEmbedding x‖}
  have hc : IsClosed S := isClosed_le (weylRootAction f).continuous.norm
    (numberRootMap.continuous.norm.add (continuous_const.mul numberEmbedding.continuous.norm))
  have hd : Dense S := numberRootCore_dense.mono (by
    intro x hx
    change ‖weylRootAction f x‖ ≤ _
    rw [weylRootAction_core f ⟨x, hx⟩]
    exact weylRootCoreAction_bound f ⟨x, hx⟩)
  have he : S = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  exact (Set.eq_univ_iff_forall.mp he) u

def weylRootInput (f : OneParticleSpace) : NumberRoot →ₗ[ℂ] NumberRoot where
  toFun u := ⟨weyl f (u : Space), by
    have h := weylRootAction_graph f (numberRootCoordinates u)
    rw [numberEmbedding_coordinates] at h
    obtain ⟨v, hv, _⟩ := (numberPower (1 / 2)).mem_graph_iff.mp h
    change (v : Space) = weyl f (u : Space) at hv
    rw [← hv]
    exact v.property⟩
  map_add' u v := Subtype.ext ((weyl f).map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext ((weyl f).map_smul c (u : Space))

@[simp] theorem weylRootInput_coe (f : OneParticleSpace) (u : NumberRoot) :
    (weylRootInput f u : Space) = weyl f (u : Space) := rfl

theorem weylRootInput_action (f : OneParticleSpace) (u : NumberRoot) :
    numberPower (1 / 2) (weylRootInput f u) = weylRootAction f (numberRootCoordinates u) := by
  have h := weylRootAction_graph f (numberRootCoordinates u)
  rw [numberEmbedding_coordinates] at h
  exact (numberPower (1 / 2)).mem_graph_snd_inj
    ((numberPower (1 / 2)).mem_graph (weylRootInput f u)) h rfl

/-- The sharp Weyl number-root bound holds on the full maximal form domain. -/
theorem weyl_numberRoot_bound (f : OneParticleSpace) (u : NumberRoot) :
    ‖numberPower (1 / 2) (weylRootInput f u)‖ ≤
      ‖numberPower (1 / 2) u‖ + ‖f‖ * ‖(u : Space)‖ := by
  rw [weylRootInput_action]
  have h := weylRootAction_bound f (numberRootCoordinates u)
  rwa [numberRootMap_coordinates, numberEmbedding_coordinates] at h

theorem weyl_mem_numberRoot_iff (f : OneParticleSpace) (u : Space) :
    weyl f u ∈ (numberPower (1 / 2)).domain ↔ u ∈ (numberPower (1 / 2)).domain := by
  constructor
  · intro hu
    have h := (weylRootInput (-f) ⟨weyl f u, hu⟩).property
    change weyl (-f) (weyl f u) ∈ (numberPower (1 / 2)).domain at h
    rw [← weyl_symm, LinearIsometryEquiv.symm_apply_apply] at h
    exact h
  · intro hu
    exact (weylRootInput f ⟨u, hu⟩).property

theorem weyl_numberRoot_domain (f : OneParticleSpace) :
    (weyl f) '' ((numberPower (1 / 2)).domain : Set Space) =
      ((numberPower (1 / 2)).domain : Set Space) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (weyl_mem_numberRoot_iff f v).mpr hv
  · intro hu
    refine ⟨(weyl f).symm u, ?_, (weyl f).apply_symm_apply u⟩
    rw [weyl_symm]
    exact (weyl_mem_numberRoot_iff (-f) u).mpr hu

end Fock
