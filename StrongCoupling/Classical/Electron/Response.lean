module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import StrongCoupling.Classical.Electron.EnergySpace

/-!
# Riesz representation of the reduced electron response
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ContDiff Topology InnerProductSpace
namespace StrongCoupling.Pekar

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

/-- The zeroth-coordinate inclusion of the energy-normed orthogonal subspace. -/
def electronEnergyInclusion :
    letI : SeminormedAddCommGroup (electronOrthogonal u) :=
      (electronEnergyNormedGroup u hmass henergy r hr hpos hu).toSeminormedAddCommGroup
    (electronOrthogonal u) →L[ℂ] L²₃ := by
  letI : SeminormedAddCommGroup (electronOrthogonal u) :=
    (electronEnergyNormedGroup u hmass henergy r hr hpos hu).toSeminormedAddCommGroup
  refine ⟨(coordinate 1 (MultiIndex.zero 1)).toLinearMap.comp
    (electronOrthogonal u).subtype, ?_⟩
  exact (coordinate 1 (MultiIndex.zero 1)).continuous.comp continuous_subtype_val

/-- Riesz representation in the energy space, with values in H¹. -/
def reducedInverseH1 : L²₃ →L[ℂ] WeakSpace 1 := by
  let N := electronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := electronEnergyInner u hmass henergy r hr hpos hu
  letI : NormedAddCommGroup (electronOrthogonal u) := N
  letI : SeminormedAddCommGroup (electronOrthogonal u) := N.toSeminormedAddCommGroup
  letI : Norm (electronOrthogonal u) := N.toNorm
  letI : UniformSpace (electronOrthogonal u) := N.toMetricSpace.toUniformSpace
  letI : Inner ℂ (electronOrthogonal u) := I.toInner
  letI : InnerProductSpace ℂ (electronOrthogonal u) := I
  letI : CompleteSpace (electronOrthogonal u) := electronEnergy_complete u hmass henergy r hr hpos hu
  let J := electronEnergyInclusion u
  let L : (electronOrthogonal u) →L[ℂ] WeakSpace 1 :=
    ⟨(electronOrthogonal u).subtype, continuous_subtype_val⟩
  exact L.comp J.adjoint

lemma reducedInverseH1_mem (f : L²₃) :
    reducedInverseH1 u hmass henergy r hr hpos hu f ∈ electronOrthogonal u := by
  let N := electronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := electronEnergyInner u hmass henergy r hr hpos hu
  let : NormedAddCommGroup (electronOrthogonal u) := N
  let : SeminormedAddCommGroup (electronOrthogonal u) := N.toSeminormedAddCommGroup
  let : Norm (electronOrthogonal u) := N.toNorm
  let : UniformSpace (electronOrthogonal u) := N.toMetricSpace.toUniformSpace
  let : Inner ℂ (electronOrthogonal u) := I.toInner
  let : InnerProductSpace ℂ (electronOrthogonal u) := I
  let : CompleteSpace (electronOrthogonal u) := electronEnergy_complete u hmass henergy r hr hpos hu
  exact ((electronEnergyInclusion u).adjoint f).property

/-- Variational characterization of the reduced inverse on test vectors orthogonal to the
minimizer. -/
theorem reducedInverseH1_spec (f : L²₃) (x : WeakSpace 1)
    (hx : x ∈ electronOrthogonal u) :
    electronSesq u hmass henergy x (reducedInverseH1 u hmass henergy r hr hpos hu f) =
      ⟪x.val (MultiIndex.zero 1), f⟫_ℂ := by
  let N := electronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := electronEnergyInner u hmass henergy r hr hpos hu
  let : NormedAddCommGroup (electronOrthogonal u) := N
  let : SeminormedAddCommGroup (electronOrthogonal u) := N.toSeminormedAddCommGroup
  let : Norm (electronOrthogonal u) := N.toNorm
  let : UniformSpace (electronOrthogonal u) := N.toMetricSpace.toUniformSpace
  let : Inner ℂ (electronOrthogonal u) := I.toInner
  let : InnerProductSpace ℂ (electronOrthogonal u) := I
  let : CompleteSpace (electronOrthogonal u) := electronEnergy_complete u hmass henergy r hr hpos hu
  let J := electronEnergyInclusion u
  let x' : electronOrthogonal u := ⟨x, hx⟩
  exact J.adjoint_inner_right x' f

/-- The reduced inverse followed by the inclusion into L². -/
def reducedInverseL2 : L²₃ →L[ℂ] L²₃ :=
  (coordinate 1 (MultiIndex.zero 1)).comp
    (reducedInverseH1 u hmass henergy r hr hpos hu)

@[simp] lemma reducedInverseL2_apply (f : L²₃) :
    reducedInverseL2 u hmass henergy r hr hpos hu f =
      (reducedInverseH1 u hmass henergy r hr hpos hu f).val (MultiIndex.zero 1) := rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

lemma reducedInverseL2_self_pairing (f : L²₃) :
    ⟪reducedInverseL2 u hmass henergy r hr hpos hu f, f⟫_ℂ =
      (electronForm u (reducedInverseH1 u hmass henergy r hr hpos hu f) : ℂ) := by
  exact (reducedInverseH1_spec u hmass henergy r hr hpos hu f _
    (reducedInverseH1_mem u hmass henergy r hr hpos hu f)).symm.trans
      (electronSesq_self u hmass henergy _)

lemma reducedInverseL2_hermitian (f g : L²₃) :
    ⟪reducedInverseL2 u hmass henergy r hr hpos hu f, g⟫_ℂ =
      ⟪f, reducedInverseL2 u hmass henergy r hr hpos hu g⟫_ℂ := by
  let R := reducedInverseH1 u hmass henergy r hr hpos hu
  calc
    _ = electronSesq u hmass henergy (R f) (R g) :=
      (reducedInverseH1_spec u hmass henergy r hr hpos hu g (R f)
        (reducedInverseH1_mem u hmass henergy r hr hpos hu f)).symm
    _ = star (electronSesq u hmass henergy (R g) (R f)) :=
      (electronSesq_conj_symm u hmass henergy (R f) (R g)).symm
    _ = star ⟪(R g).val (MultiIndex.zero 1), f⟫_ℂ :=
      congrArg star (reducedInverseH1_spec u hmass henergy r hr hpos hu f (R g)
        (reducedInverseH1_mem u hmass henergy r hr hpos hu g))
    _ = _ := inner_conj_symm _ _

lemma reducedInverseL2_positive :
    (reducedInverseL2 u hmass henergy r hr hpos hu).IsPositive := by
  refine ⟨reducedInverseL2_hermitian u hmass henergy r hr hpos hu, ?_⟩
  intro f
  change 0 ≤ (⟪reducedInverseL2 u hmass henergy r hr hpos hu f, f⟫_ℂ).re
  rw [reducedInverseL2_self_pairing]
  exact electronForm_nonneg u hmass henergy _

lemma reducedInverseL2_selfAdjoint :
    IsSelfAdjoint (reducedInverseL2 u hmass henergy r hr hpos hu) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (reducedInverseL2_hermitian u hmass henergy r hr hpos hu)

/-- The reciprocal spectral gap bounds the norm of the reduced inverse. -/
theorem exists_reducedInverse_gap_bound :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ f : L²₃,
        ‖reducedInverseL2 u hmass henergy r hr hpos hu f‖ ≤ γ⁻¹ * ‖f‖) ∧
      ‖reducedInverseL2 u hmass henergy r hr hpos hu‖ ≤ γ⁻¹ := by
  obtain ⟨γ, hγ, hgap⟩ := exists_electronForm_l2_gap u hmass henergy r hr hpos hu
  have hbound (f : L²₃) :
      ‖reducedInverseL2 u hmass henergy r hr hpos hu f‖ ≤ γ⁻¹ * ‖f‖ := by
    let v := reducedInverseH1 u hmass henergy r hr hpos hu f
    have hv := (mem_electronOrthogonal u v).mp
      (reducedInverseH1_mem u hmass henergy r hr hpos hu f)
    have hg := hgap v hv
    have he := congrArg Complex.re (reducedInverseL2_self_pairing u hmass henergy r hr hpos hu f)
    have hi := (Complex.re_le_norm ⟪reducedInverseL2 u hmass henergy r hr hpos hu f, f⟫_ℂ).trans
      (norm_inner_le_norm _ _)
    have hs : γ * ‖v.val (MultiIndex.zero 1)‖ ^ 2 ≤
        ‖v.val (MultiIndex.zero 1)‖ * ‖f‖ := by
      change (⟪v.val (MultiIndex.zero 1), f⟫_ℂ).re = electronForm u v at he
      change (⟪v.val (MultiIndex.zero 1), f⟫_ℂ).re ≤
        ‖v.val (MultiIndex.zero 1)‖ * ‖f‖ at hi
      exact hg.trans (he.symm.le.trans hi)
    change ‖v.val (MultiIndex.zero 1)‖ ≤ γ⁻¹ * ‖f‖
    by_cases hz : ‖v.val (MultiIndex.zero 1)‖ = 0
    · rw [hz]
      exact mul_nonneg (inv_nonneg.mpr hγ.le) (norm_nonneg _)
    have hp : 0 < ‖v.val (MultiIndex.zero 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hm : (γ * ‖v.val (MultiIndex.zero 1)‖) * ‖v.val (MultiIndex.zero 1)‖ ≤
        ‖f‖ * ‖v.val (MultiIndex.zero 1)‖ := by nlinarith [hs]
    have hlin := (mul_le_mul_iff_left₀ hp).mp hm
    have hd : ‖v.val (MultiIndex.zero 1)‖ ≤ ‖f‖ / γ := (le_div_iff₀ hγ).mpr (by nlinarith)
    simpa only [div_eq_mul_inv, mul_comm] using hd
  exact ⟨γ, hγ, hbound, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le) hbound⟩

end StrongCoupling.Pekar

end
