module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Uniqueness.Orbit

/-!
# Distance of minimizing sequences to the orbit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Pekar

def h1OrbitDistance (ψ u : WeakSpace 1) : ℝ :=
  sInf (Set.range (fun p : ℝ × ℝ³ =>
    ‖u - Complex.exp ((p.1 : ℂ) * Complex.I) • translate 1 p.2 ψ‖))

lemma h1OrbitDistance_nonneg (ψ u : WeakSpace 1) :
    0 ≤ h1OrbitDistance ψ u := by
  apply le_csInf (Set.range_nonempty _)
  rintro r ⟨p, rfl⟩
  exact norm_nonneg _

lemma h1OrbitDistance_le (ψ u : WeakSpace 1)
    (θ : ℝ) (a : ℝ³) :
    h1OrbitDistance ψ u ≤
      ‖u - Complex.exp ((θ : ℂ) * Complex.I) • translate 1 a ψ‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨p, rfl⟩
    exact norm_nonneg _
  · exact ⟨(θ, a), rfl⟩

set_option maxHeartbeats 500000 in
/-- The inverse phase and translation give a competitor that bounds the
orbit distance by the aligned error. -/
lemma h1OrbitDistance_le_aligned_norm (ψ u : WeakSpace 1)
    (θ : ℝ) (a : ℝ³) :
    h1OrbitDistance ψ u ≤
      ‖Complex.exp ((θ : ℂ) * Complex.I) • translate 1 a u - ψ‖ := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let zi := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  have hzi : ‖zi‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θ)
  have hiz : zi * z = 1 := by
    dsimp only [zi, z]
    rw [← Complex.exp_add]
    have harg : (((-θ : ℝ) : ℂ) * Complex.I) + (θ : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [harg, Complex.exp_zero]
  have he : ‖u - zi • translate 1 (-a) ψ‖ =
      ‖z • translate 1 a u - ψ‖ := by
    calc
      _ = ‖translate 1 (-a) (zi • (z • translate 1 a u - ψ))‖ := by
        rw [(translate 1 (-a)).map_smul,
          (translate 1 (-a)).map_sub, smul_sub,
          (translate 1 (-a)).map_smul,
          translate_neg_left, smul_smul, hiz, one_smul]
      _ = ‖zi • (z • translate 1 a u - ψ)‖ := (translate 1 (-a)).norm_map _
      _ = _ := by rw [norm_smul zi, hzi, one_mul]
  exact le_trans (h1OrbitDistance_le ψ u (-θ) (-a)) he.le

/-- The entire normalized minimizing sequence approaches the exact orbit,
not merely a single extracted subsequence. The subsequence criterion is
proved in Mathlib by contradiction from a subsequence staying outside a
neighborhood of zero. -/
theorem minimizing_sequence_orbit_distance_tendsto_zero
    (ψ : WeakSpace 1)
    (hψmass : ‖ψ.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hψenergy : electronEnergy ψ = massEnergy 1)
    (v : ℕ → WeakSpace 1)
    (hmass : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => electronEnergy (v n)) atTop (𝓝 (massEnergy 1))) :
    Tendsto (fun n => h1OrbitDistance ψ (v n)) atTop (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨σ, hσ, θ, q, ht⟩ := minimizing_sequence_compactness_modulo_orbit
    ψ hψmass hψenergy (fun n => v (ns n)) (fun n => hmass (ns n)) (henergy.comp hns)
  refine ⟨σ, ?_⟩
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp ht
  exact squeeze_zero
    (fun n => h1OrbitDistance_nonneg ψ (v (ns (σ n))))
    (fun n => h1OrbitDistance_le_aligned_norm ψ (v (ns (σ n))) θ (q n)) hn

end StrongCoupling.Pekar

end
