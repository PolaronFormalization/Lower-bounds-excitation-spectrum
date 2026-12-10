module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Stability.Local

/-!
# Global electron stability and the field energy envelope
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

/-- Every sufficiently low normalized electron lies in the fixed local orbit
neighborhood. The constant is derived from minimizing-sequence compactness. -/
theorem exists_localStability_energy_tube :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖^2 = 1 →
      electronEnergy u - massEnergy 1 < γ →
      h1OrbitDistance centeredMinimizer u < localStabilityRadius / 2 := by
  have hex : ∃ γ : ℝ, 0 < γ ∧ ∀ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖^2 = 1 →
      electronEnergy u - massEnergy 1 < γ →
      h1OrbitDistance centeredMinimizer u < localStabilityRadius / 2 := by
    by_contra hn
    push Not at hn
    have hv (n : ℕ) := hn (1 / (n+1 : ℝ)) (by positivity)
    choose u hm he hd using hv
    have hgap : Tendsto (fun n => electronEnergy (u n)-massEnergy 1) atTop (𝓝 0) :=
      squeeze_zero (fun n => sub_nonneg.mpr (massEnergy_le (hm n)))
        (fun n => (he n).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have henergy : Tendsto (fun n => electronEnergy (u n)) atTop (𝓝 (massEnergy 1)) := by
      simpa only [sub_add_cancel,zero_add] using hgap.add_const (massEnergy 1)
    have horbit := minimizing_sequence_orbit_distance_tendsto_zero
      centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy u hm henergy
    have hδ : localStabilityRadius / 2 ≤ 0 :=
      ge_of_tendsto horbit (Eventually.of_forall hd)
    linarith [localStability_constants_pos.2.2.1]
  obtain ⟨γ,hγ,hγu⟩ := hex
  refine ⟨min γ 1,lt_min hγ (by norm_num),min_le_right _ _,?_⟩
  intro u hm he
  exact hγu u hm (he.trans_le (min_le_left _ _))

/-- For unit-mass electrons at most one unit above the Pekar energy,
the energy excess controls the squared H¹ distance from the minimizer orbit. -/
theorem global_electron_stability :
    ∃ c : ℝ, 0 < c ∧ ∀ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖^2 = 1 →
      electronEnergy u ≤ massEnergy 1 + 1 →
      c * (h1OrbitDistance centeredMinimizer u)^2 ≤
        electronEnergy u - massEnergy 1 := by
  obtain ⟨γ,hγ,hγ1,htube⟩ := exists_localStability_energy_tube
  let D : ℝ := (unitSublevelBound + ‖centeredMinimizer‖)^2
  have hM : 0 < unitSublevelBound := Real.sqrt_pos.mpr (by positivity)
  have hD : 0 < D := sq_pos_of_pos (add_pos_of_pos_of_nonneg hM (norm_nonneg _))
  have hc := localStability_constants_pos.2.2.2
  refine ⟨min localStabilityConstant (γ/D),lt_min hc (div_pos hγ hD),?_⟩
  intro u hm he
  have hd0 := h1OrbitDistance_nonneg centeredMinimizer u
  have hdist : h1OrbitDistance centeredMinimizer u ≤
      unitSublevelBound + ‖centeredMinimizer‖ := by
    have hh := h1OrbitDistance_le centeredMinimizer u 0 0
    change h1OrbitDistance centeredMinimizer u ≤
      ‖u-orbitAction (0,0) centeredMinimizer‖ at hh
    rw [orbitAction_zero] at hh
    calc
      _ ≤ ‖u-centeredMinimizer‖ := hh
      _ ≤ ‖u‖+‖centeredMinimizer‖ := norm_sub_le u centeredMinimizer
      _ ≤ _ := add_le_add (norm_le_of_unit_sublevel u hm he) (le_rfl : ‖centeredMinimizer‖ ≤ ‖centeredMinimizer‖)
  have hdist2 : (h1OrbitDistance centeredMinimizer u)^2 ≤ D := by
    have hh := mul_self_le_mul_self hd0 hdist
    dsimp only [D]
    nlinarith only [hh]
  by_cases hnear : h1OrbitDistance centeredMinimizer u < localStabilityRadius / 2
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (local_orbital_stability u hm hnear)
  · have hg : γ ≤ electronEnergy u - massEnergy 1 :=
      le_of_not_gt (fun hh => hnear (htube u hm hh))
    have hscale : (γ/D) * (h1OrbitDistance centeredMinimizer u)^2 ≤ γ := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hD).mpr (mul_le_mul_of_nonneg_left hdist2 hγ.le)
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hscale).trans hg

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
namespace StrongCoupling.Pekar

/-- The normalized-electron field infimum lies between the Pekar
minimum and the chosen-orbit quadratic trial value. -/
theorem jointEnergy_infimum_envelope (η : L²₃) :
    massEnergy 1 ≤
      sInf ((fun u : WeakSpace 1 => jointEnergy u η) ''
        {u | ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1}) ∧
      sInf ((fun u : WeakSpace 1 => jointEnergy u η) ''
        {u | ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1}) ≤
        massEnergy 1 + ‖η - centeredField‖ ^ 2 := by
  exact fieldEnergy_bounds_of_minimizer centeredMinimizer_mass centeredMinimizer_energy η

end StrongCoupling.Pekar

end
