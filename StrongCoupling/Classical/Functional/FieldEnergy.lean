module

public import StrongCoupling.Classical.Functional.Infimum

/-!
# Minimization in either order

The field functional is the variational infimum of the joint energy over
electrons of mass one. Minimizing it over all complex L² fields gives the
same value as the constrained Pekar–Choquard infimum. No existence theorem
for minimizing electrons is needed for this equality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz
open scoped InnerProductSpace

namespace StrongCoupling.Pekar

local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ volume

/-- Express the joint functional using the field-electron interaction. -/
theorem jointEnergy_eq (u : WeakSpace 1) (η : L²₃) :
    jointEnergy u η = gradientNorm u ^ 2 - 2 * (⟪η, optimalField u⟫_ℂ).re + ‖η‖ ^ 2 := by
  unfold jointEnergy fieldContribution optimalField
  ring

def unitSublevelBound : ℝ := Real.sqrt (coercivityConstant ^ 2 + 3)

/-- A uniform H¹ bound on the first sublevel above the unit-mass infimum. -/
theorem norm_le_of_unit_sublevel (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u ≤ massEnergy 1 + 1) :
    ‖u‖ ≤ unitSublevelBound := by
  have h6 : ‖u.val (MultiIndex.zero 1)‖ ^ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hmass, one_pow]
  have he := norm_sq_le_energy u
  rw [hmass, h6, mul_one] at he
  have hb : ‖u‖ ^ 2 ≤ coercivityConstant ^ 2 + 3 := by
    linarith [massEnergy_one_neg]
  have hs := Real.sq_sqrt (show 0 ≤ coercivityConstant ^ 2 + 3 by positivity)
  unfold unitSublevelBound
  nlinarith [norm_nonneg u, Real.sqrt_nonneg (coercivityConstant ^ 2 + 3)]

/-- Energy excess splits into the electron excess and a field displacement. -/
theorem jointEnergy_excess_square (u : WeakSpace 1) (η : L²₃) :
    jointEnergy u η - massEnergy 1 =
      electronEnergy u - massEnergy 1 + ‖η - optimalField u‖ ^ 2 := by
  rw [jointEnergy_eq_add_sq]
  ring

/-- The two scalar squares control large field norms. -/
theorem jointEnergy_growth_lower_bound (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) (η : L²₃) :
    (1 / 2 : ℝ) * ‖η‖ ^ 2 - coercivityConstant ^ 2 ≤ jointEnergy u η := by
  have hσ := norm_optimalField_sq_le_normalized u hmass
  have ht : ‖η‖ ≤ ‖η - optimalField u‖ + ‖optimalField u‖ := by
    calc
      _ = ‖η - optimalField u + optimalField u‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg η) ht 2
  have he := jointEnergy_eq_add_sq u η
  unfold electronEnergy at he
  nlinarith [sq_nonneg (‖η - optimalField u‖ - ‖optimalField u‖),
    sq_nonneg (gradientNorm u - coercivityConstant)]

lemma jointEnergy_values_nonempty (η : L²₃) :
    ((fun u : WeakSpace 1 => jointEnergy u η) ''
      {u | ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1}).Nonempty :=
  (massConstraint_nonempty (m := 1) zero_le_one).image _

lemma bddBelow_jointEnergy_values (η : L²₃) :
    BddBelow ((fun u : WeakSpace 1 => jointEnergy u η) ''
      {u | ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1}) := by
  refine ⟨(1 / 2 : ℝ) * ‖η‖ ^ 2 - coercivityConstant ^ 2, ?_⟩
  rintro E ⟨u, hu, rfl⟩
  exact jointEnergy_growth_lower_bound u hu η

/-- The variational field functional obtained by minimizing over unit-mass electrons. -/
def fieldEnergy (η : L²₃) : ℝ :=
  sInf ((fun u : WeakSpace 1 => jointEnergy u η) ''
    {u | ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1})

/-- Lower bounds for the variational field energy. -/
theorem fieldEnergy_lower_bound (η : L²₃) :
    max (massEnergy 1) ((1 / 2 : ℝ) * ‖η‖ ^ 2 - coercivityConstant ^ 2) ≤
      fieldEnergy η := by
  apply le_csInf (jointEnergy_values_nonempty η)
  rintro E ⟨u, hu, rfl⟩
  exact max_le ((massEnergy_le hu).trans (electronEnergy_le_jointEnergy u η))
    (jointEnergy_growth_lower_bound u hu η)

theorem fieldEnergy_le_jointEnergy {u : WeakSpace 1}
    (hm : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) (η : L²₃) :
    fieldEnergy η ≤ jointEnergy u η :=
  csInf_le (bddBelow_jointEnergy_values η) ⟨u, hm, rfl⟩

theorem massEnergy_le_fieldEnergy (η : L²₃) :
    massEnergy 1 ≤ fieldEnergy η :=
  (le_max_left _ _).trans (fieldEnergy_lower_bound η)

theorem bddBelow_fieldEnergy : BddBelow (Set.range fieldEnergy) := by
  refine ⟨massEnergy 1, ?_⟩
  rintro _ ⟨η, rfl⟩
  exact massEnergy_le_fieldEnergy η

/-- Minimizing in either order gives the same energy, independently of attainment. -/
theorem sInf_fieldEnergy : sInf (Set.range fieldEnergy) = massEnergy 1 := by
  apply le_antisymm
  · apply le_massEnergy zero_le_one
    intro u hm
    exact (csInf_le bddBelow_fieldEnergy (Set.mem_range_self (optimalField u))).trans
      ((fieldEnergy_le_jointEnergy hm _).trans_eq (jointEnergy_optimalField u))
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨η, rfl⟩
    exact massEnergy_le_fieldEnergy η

/-- Equality in the joint lower bound characterizes the minimizing pairs. -/
theorem jointEnergy_eq_massEnergy_iff {u : WeakSpace 1}
    (hm : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) (η : L²₃) :
    jointEnergy u η = massEnergy 1 ↔
      electronEnergy u = massEnergy 1 ∧ η = optimalField u := by
  constructor
  · intro h
    have he := le_antisymm ((electronEnergy_le_jointEnergy u η).trans_eq h) (massEnergy_le hm)
    exact ⟨he, (jointEnergy_eq_electronEnergy_iff _ _).mp (h.trans he.symm)⟩
  · rintro ⟨he, rfl⟩
    exact (jointEnergy_optimalField u).trans he

/-- Any normalized minimizing electron supplies a quadratic upper bound at its field. -/
theorem fieldEnergy_bounds_of_minimizer {u : WeakSpace 1}
    (hm : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) (he : electronEnergy u = massEnergy 1)
    (η : L²₃) :
    massEnergy 1 ≤ fieldEnergy η ∧ fieldEnergy η ≤ massEnergy 1 + ‖η - optimalField u‖ ^ 2 := by
  refine ⟨massEnergy_le_fieldEnergy _, (fieldEnergy_le_jointEnergy hm η).trans_eq ?_⟩
  rw [jointEnergy_eq_add_sq, he]

theorem fieldEnergy_optimalField_of_minimizer {u : WeakSpace 1}
    (hm : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) (he : electronEnergy u = massEnergy 1) :
    fieldEnergy (optimalField u) = massEnergy 1 :=
  le_antisymm ((fieldEnergy_le_jointEnergy hm _).trans_eq ((jointEnergy_optimalField _).trans he))
    (massEnergy_le_fieldEnergy _)


end StrongCoupling.Pekar
