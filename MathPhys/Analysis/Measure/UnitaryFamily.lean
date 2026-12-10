module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Pointwise unitary families on L²

A strongly continuous family of Hilbert-space unitaries acts unitarily
on Bochner L² by pointwise application. Joint continuity follows from
strong continuity and the common Lipschitz bound one. In particular,
operator-norm measurability is unnecessary.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathPhys.L2

variable {T H : Type*} [TopologicalSpace T] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- Strongly continuous unitaries act jointly continuously on parameters and vectors. -/
theorem continuous_unitary_apply (U : T → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun t => U t u)) :
    Continuous (fun p : T × H => U p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, u⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ : Tendsto (fun p : T × H => ‖p.2 - u‖) (𝓝 (t, u)) (𝓝 0) := by
    simpa using (continuous_snd.continuousAt (x := (t, u))).sub_const u |>.norm
  have h₂ : Tendsto (fun p : T × H => ‖U p.1 u - U t u‖) (𝓝 (t, u)) (𝓝 0) := by
    simpa using ((hU u).comp continuous_fst).continuousAt (x := (t, u))
      |>.sub_const (U t u) |>.norm
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun p => ?_) (by simpa using h₁.add h₂)
  calc
    ‖U p.1 p.2 - U t u‖ ≤ ‖U p.1 p.2 - U p.1 u‖ + ‖U p.1 u - U t u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖p.2 - u‖ + ‖U p.1 u - U t u‖ := by rw [← map_sub, (U p.1).norm_map]

/-- Taking inverses preserves strong continuity for a family of unitaries. -/
theorem continuous_unitary_symm (U : T → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun t => U t u)) (u : H) :
    Continuous (fun t => (U t).symm u) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := ((hU ((U t₀).symm u)).continuousAt (x := t₀)).const_sub u |>.norm
  have he (t : T) : ‖(U t).symm u - (U t₀).symm u‖ = ‖u - U t ((U t₀).symm u)‖ := by
    rw [← (U t).norm_map, map_sub, (U t).apply_symm_apply]
  simp_rw [he]
  simpa using h

variable {X : Type*} [PseudoMetricSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X}

/-- Pointwise application remains square-integrable and strongly measurable. -/
theorem unitaryFamily_memLp (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) (u : Lp H 2 μ) :
    MemLp (fun x => U x (u x)) 2 μ := by
  apply (Lp.memLp u).of_le
    (((continuous_unitary_apply U hU).comp_stronglyMeasurable
      (stronglyMeasurable_id.prodMk (Lp.stronglyMeasurable u))).aestronglyMeasurable)
  exact Eventually.of_forall (fun x => (U x).norm_map (u x) |>.le)

/-- Application of a strongly continuous unitary family to an L² vector. -/
def unitaryFamilyMap (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) (u : Lp H 2 μ) : Lp H 2 μ :=
  (unitaryFamily_memLp U hU u).toLp _

theorem unitaryFamilyMap_ae (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) (u : Lp H 2 μ) :
    unitaryFamilyMap U hU u =ᵐ[μ] fun x => U x (u x) :=
  (unitaryFamily_memLp U hU u).coeFn_toLp

theorem unitaryFamilyMap_norm (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) (u : Lp H 2 μ) :
    ‖unitaryFamilyMap U hU u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq (𝕜 := ℂ), norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [unitaryFamilyMap_ae U hU u] with x hx
  rw [hx, (U x).norm_map]

theorem unitaryFamilyMap_add (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) (u v : Lp H 2 μ) :
    unitaryFamilyMap U hU (u + v) = unitaryFamilyMap U hU u + unitaryFamilyMap U hU v := by
  apply Lp.ext
  filter_upwards [unitaryFamilyMap_ae U hU (u + v), unitaryFamilyMap_ae U hU u,
    unitaryFamilyMap_ae U hU v, Lp.coeFn_add u v,
    Lp.coeFn_add (unitaryFamilyMap U hU u) (unitaryFamilyMap U hU v)] with x hs hu hv hin hout
  rw [hs, hin, Pi.add_apply, map_add, hout, Pi.add_apply, hu, hv]

theorem unitaryFamilyMap_smul (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) (c : ℂ) (u : Lp H 2 μ) :
    unitaryFamilyMap U hU (c • u) = c • unitaryFamilyMap U hU u := by
  apply Lp.ext
  filter_upwards [unitaryFamilyMap_ae U hU (c • u), unitaryFamilyMap_ae U hU u,
    Lp.coeFn_smul c u, Lp.coeFn_smul c (unitaryFamilyMap U hU u)] with x hs hu hin hout
  rw [hs, hin, Pi.smul_apply, map_smul, hout, Pi.smul_apply, hu]

theorem unitaryFamilyMap_inverse (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) (u : Lp H 2 μ) :
    unitaryFamilyMap U hU
      (unitaryFamilyMap (fun x => (U x).symm) (continuous_unitary_symm U hU) u) = u := by
  apply Lp.ext
  filter_upwards [unitaryFamilyMap_ae U hU _,
    unitaryFamilyMap_ae (fun x => (U x).symm) (continuous_unitary_symm U hU) u] with x hout hin
  rw [hout, hin, (U x).apply_symm_apply]

/-- The unitary induced on Bochner L² by a strongly continuous unitary family. -/
def unitaryFamily (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) : Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := unitaryFamilyMap U hU
          map_add' := unitaryFamilyMap_add U hU
          map_smul' := unitaryFamilyMap_smul U hU }
      norm_map' := unitaryFamilyMap_norm U hU }
    (fun u => ⟨unitaryFamilyMap (fun x => (U x).symm) (continuous_unitary_symm U hU) u,
      unitaryFamilyMap_inverse U hU u⟩)

theorem unitaryFamily_ae (U : X → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ u, Continuous (fun x => U x u)) (u : Lp H 2 μ) :
    unitaryFamily U hU u =ᵐ[μ] fun x => U x (u x) := unitaryFamilyMap_ae U hU u

end MathPhys.L2
