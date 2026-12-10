module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Monotone
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Stability.Global

/-!
# Stability of the field energy relative to the translation orbit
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
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

def fieldOrbitDistance (f : L²₃) : ℝ :=
  Metric.infDist f (Set.range (fun q : ℝ³ => lpTranslation 2 q centeredField))

lemma fieldOrbitDistance_nonneg (f : L²₃) : 0 ≤ fieldOrbitDistance f :=
  Metric.infDist_nonneg

/-- Agreement with the real infimum of translation distances. -/
theorem fieldOrbitDistance_eq_infimum (f : L²₃) :
    fieldOrbitDistance f = sInf (Set.range (fun q : ℝ³ =>
      ‖f-lpTranslation 2 q centeredField‖)) := by
  have hg := Metric.isGLB_infDist (x := f)
    (Set.range_nonempty (fun q : ℝ³ => lpTranslation 2 q centeredField))
  have he : (dist f ·) '' Set.range (fun q : ℝ³ => lpTranslation 2 q centeredField) =
      Set.range (fun q : ℝ³ => ‖f-lpTranslation 2 q centeredField‖) := by
    ext r
    simp [dist_eq_norm]
  rw [he] at hg
  exact hg.unique (isGLB_csInf (Set.range_nonempty _) ⟨0,by rintro r ⟨q,rfl⟩; exact norm_nonneg _⟩)

lemma fieldOrbitDistance_le_norm (f : L²₃) (q : ℝ³) :
    fieldOrbitDistance f ≤ ‖f-lpTranslation 2 q centeredField‖ := by
  unfold fieldOrbitDistance
  simpa only [dist_eq_norm] using
    (Metric.infDist_le_dist_of_mem (x := f)
      (Set.mem_range_self (f := fun q : ℝ³ => lpTranslation 2 q centeredField) q))

lemma fieldOrbitDistance_triangle (f g : L²₃) :
    fieldOrbitDistance f ≤ ‖f-g‖ + fieldOrbitDistance g := by
  unfold fieldOrbitDistance
  have hh := Metric.infDist_le_infDist_add_dist (x := f) (y := g)
    (s := Set.range (fun q : ℝ³ => lpTranslation 2 q centeredField))
  have hh' : Metric.infDist f (Set.range (fun q : ℝ³ => lpTranslation 2 q centeredField)) ≤
      Metric.infDist g (Set.range (fun q : ℝ³ => lpTranslation 2 q centeredField)) + ‖f-g‖ := by
    simpa only [dist_eq_norm] using hh
  exact hh'.trans_eq (add_comm _ _)

lemma fieldEnergy_excess_nonneg (f : L²₃) : 0 ≤ fieldEnergy f - massEnergy 1 :=
  sub_nonneg.mpr (jointEnergy_infimum_envelope f).1

def electronStabilityConstant : ℝ := Classical.choose global_electron_stability

def fieldStabilityL : ℝ := densityMapConstant * (unitSublevelBound + ‖centeredMinimizer‖)

def fieldStabilityLowConstant : ℝ :=
  2 * max 1 (fieldStabilityL^2 / electronStabilityConstant)

def fieldStabilityHighConstant : ℝ :=
  4 + 8 * coercivityConstant^2 + 4 * ‖centeredField‖^2

def fieldStabilityConstant : ℝ :=
  min fieldStabilityLowConstant⁻¹ fieldStabilityHighConstant⁻¹

lemma fieldStability_constants_pos :
    0 < electronStabilityConstant ∧ 0 < fieldStabilityL ∧
      0 < fieldStabilityLowConstant ∧ 0 < fieldStabilityHighConstant ∧
      0 < fieldStabilityConstant := by
  have hc : 0 < electronStabilityConstant :=
    (Classical.choose_spec global_electron_stability).1
  have hM : 0 < unitSublevelBound := Real.sqrt_pos.mpr (by positivity)
  have hL : 0 < fieldStabilityL := mul_pos densityMapConstant_pos
    (add_pos_of_pos_of_nonneg hM (norm_nonneg _))
  have hlo : 0 < fieldStabilityLowConstant :=
    mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _))
  have hhi : 0 < fieldStabilityHighConstant := by unfold fieldStabilityHighConstant; positivity
  exact ⟨hc,hL,hlo,hhi,lt_min (inv_pos.mpr hlo) (inv_pos.mpr hhi)⟩

/-- Density fields inherit electron orbital distance control with exactly
L=J(M+P). The GLB argument uses no minimizing phase or translation. -/
theorem optimalField_orbit_distance_le (u : WeakSpace 1)
    (hm : ‖u.val (MultiIndex.zero 1)‖^2 = 1)
    (he : electronEnergy u ≤ massEnergy 1 + 1) :
    fieldOrbitDistance (optimalField u) ≤
      fieldStabilityL * h1OrbitDistance centeredMinimizer u := by
  have hL := fieldStability_constants_pos.2.1
  have hh : fieldOrbitDistance (optimalField u) / fieldStabilityL ≤
      h1OrbitDistance centeredMinimizer u := by
    apply le_csInf (Set.range_nonempty _)
    rintro r ⟨p,rfl⟩
    apply (div_le_iff₀ hL).mpr
    have hp := norm_optimalField_sub_le u (orbitAction p centeredMinimizer)
    rw [orbitAction_norm] at hp
    have hc : densityMapConstant * (‖u‖+‖centeredMinimizer‖) ≤ fieldStabilityL :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_le_of_unit_sublevel u hm he)
        (le_rfl : ‖centeredMinimizer‖ ≤ ‖centeredMinimizer‖)) densityMapConstant_pos.le
    calc
      _ ≤ ‖optimalField u - lpTranslation 2 p.2 centeredField‖ :=
        fieldOrbitDistance_le_norm _ p.2
      _ = ‖optimalField u - optimalField (orbitAction p centeredMinimizer)‖ := by
        rw [orbitAction_densityField]
        rfl
      _ ≤ densityMapConstant * (‖u‖+‖centeredMinimizer‖) *
          ‖u-orbitAction p centeredMinimizer‖ := hp
      _ ≤ fieldStabilityL * ‖u-orbitAction p centeredMinimizer‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = _ := mul_comm _ _
  simpa only [mul_comm] using (div_le_iff₀ hL).mp hh

/-- The low-electron-energy prelimit bound for every complex field. -/
theorem fieldStability_low_prelimit (u : WeakSpace 1)
    (hm : ‖u.val (MultiIndex.zero 1)‖^2 = 1)
    (he : electronEnergy u ≤ massEnergy 1 + 1) (f : L²₃) :
    (fieldOrbitDistance f)^2 ≤
      fieldStabilityLowConstant * (jointEnergy u f-massEnergy 1) := by
  have hc := fieldStability_constants_pos.1
  have hC := fieldStability_constants_pos.2.2.1
  have heg := (Classical.choose_spec global_electron_stability).2 u hm he
  have he0 : 0 ≤ electronEnergy u-massEnergy 1 := sub_nonneg.mpr (massEnergy_le hm)
  have hdf := (fieldOrbitDistance_triangle f (optimalField u)).trans
    (add_le_add le_rfl (optimalField_orbit_distance_le u hm he))
  have hsq := mul_self_le_mul_self (fieldOrbitDistance_nonneg f) hdf
  have htwo : (fieldOrbitDistance f)^2 ≤ 2 * ‖f-optimalField u‖^2 +
      2 * fieldStabilityL^2 * (h1OrbitDistance centeredMinimizer u)^2 := by
    nlinarith only [hsq,sq_nonneg (‖f-optimalField u‖ -
      fieldStabilityL * h1OrbitDistance centeredMinimizer u)]
  have hC2 : 2 ≤ fieldStabilityLowConstant := by
    have hh := le_max_left (1 : ℝ) (fieldStabilityL^2 / electronStabilityConstant)
    unfold fieldStabilityLowConstant
    linarith
  have hCe : 2 * fieldStabilityL^2 ≤ fieldStabilityLowConstant * electronStabilityConstant := by
    have hh := (div_le_iff₀ hc).mp
      (le_max_right (1 : ℝ) (fieldStabilityL^2 / electronStabilityConstant))
    unfold fieldStabilityLowConstant
    nlinarith only [hh]
  have h1 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg ‖f-optimalField u‖)
  have h2 : 2 * fieldStabilityL^2 * (h1OrbitDistance centeredMinimizer u)^2 ≤
      fieldStabilityLowConstant * (electronEnergy u-massEnergy 1) := by
    calc
      _ ≤ (fieldStabilityLowConstant * electronStabilityConstant) *
          (h1OrbitDistance centeredMinimizer u)^2 := mul_le_mul_of_nonneg_right hCe (sq_nonneg _)
      _ = fieldStabilityLowConstant * (electronStabilityConstant *
          (h1OrbitDistance centeredMinimizer u)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left heg hC.le
  rw [jointEnergy_excess_square]
  nlinarith only [htwo,h1,h2]

/-- Low-energy normalized electrons approximate the field infimum. -/
theorem fieldStability_low (f : L²₃)
    (hs : fieldEnergy f-massEnergy 1 < (1/2 : ℝ)) :
    (fieldOrbitDistance f)^2 ≤
      fieldStabilityLowConstant * (fieldEnergy f-massEnergy 1) := by
  let ε (n : ℕ) : ℝ := (1 / (n+1 : ℝ)) / 4
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεbound (n : ℕ) : ε n ≤ (1/4 : ℝ) := by
    have hn : (1 : ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
    dsimp only [ε]
    norm_num only [div_one] at hh
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (4 : ℝ)
  have hex (n : ℕ) : ∃ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖^2 = 1 ∧
      fieldEnergy f ≤ jointEnergy u f ∧ jointEnergy u f < fieldEnergy f + ε n := by
    have ht : fieldEnergy f < fieldEnergy f + ε n := lt_add_of_pos_right _ (hε n)
    obtain ⟨r,⟨u,hm,rfl⟩,he⟩ := exists_lt_of_csInf_lt (jointEnergy_values_nonempty f) ht
    exact ⟨u,hm,csInf_le (bddBelow_jointEnergy_values f) ⟨u,hm,rfl⟩,he⟩
  choose u hm hl hu using hex
  have he (n : ℕ) : electronEnergy (u n) ≤ massEnergy 1 + 1 := by
    have hh := electronEnergy_le_jointEnergy (u n) f
    have hb := hu n
    have hεn := hεbound n
    linarith
  have hlower (n : ℕ) := fieldStability_low_prelimit (u n) (hm n) (he n) f
  have hgap : Tendsto (fun n => jointEnergy (u n) f-fieldEnergy f) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr (hl n))
      (fun n => by have hh := hu n; linarith) hεlim
  have ht : Tendsto (fun n => jointEnergy (u n) f-massEnergy 1) atTop
      (𝓝 (fieldEnergy f-massEnergy 1)) := by
    convert hgap.add_const (fieldEnergy f-massEnergy 1) using 1
    · funext n
      ring
    · simp
  exact ge_of_tendsto (ht.const_mul fieldStabilityLowConstant) (Eventually.of_forall hlower)

/-- The global growth bound handles the complementary field-energy range. -/
theorem fieldStability_high (f : L²₃)
    (hs : (1/2 : ℝ) ≤ fieldEnergy f-massEnergy 1) :
    (fieldOrbitDistance f)^2 ≤
      fieldStabilityHighConstant * (fieldEnergy f-massEnergy 1) := by
  have hg : (1/2 : ℝ) * ‖f‖^2 - coercivityConstant^2 ≤ fieldEnergy f :=
    (le_max_right _ _).trans (fieldEnergy_lower_bound f)
  have hn : ‖f‖^2 ≤ 2 * (fieldEnergy f-massEnergy 1) + 2 * coercivityConstant^2 := by
    linarith [massEnergy_one_neg]
  have hd : fieldOrbitDistance f ≤ ‖f‖+‖centeredField‖ := by
    calc
      _ ≤ ‖f-lpTranslation 2 (0 : ℝ³) centeredField‖ :=
        fieldOrbitDistance_le_norm f 0
      _ ≤ ‖f‖+‖lpTranslation 2 (0 : ℝ³) centeredField‖ :=
        norm_sub_le f (lpTranslation 2 (0 : ℝ³) centeredField)
      _ = _ := congrArg (‖f‖ + ·) ((lpTranslation 2 (0 : ℝ³)).norm_map centeredField)
  have hd2 := mul_self_le_mul_self (fieldOrbitDistance_nonneg f) hd
  have htwo : (fieldOrbitDistance f)^2 ≤ 2*‖f‖^2 + 2*‖centeredField‖^2 := by
    nlinarith only [hd2,sq_nonneg (‖f‖-‖centeredField‖)]
  have hc := mul_nonneg
    (by positivity : 0 ≤ 8*coercivityConstant^2 + 4*‖centeredField‖^2)
    (sub_nonneg.mpr hs)
  unfold fieldStabilityHighConstant
  nlinarith only [hn,htwo,hc]

/-- Exact global complex-field stability with the specified low/high constants.
No field compactness, reality restriction, or attained infimum is assumed. -/
theorem global_field_stability :
    0 < fieldStabilityConstant ∧ ∀ f : L²₃,
      fieldStabilityConstant * (fieldOrbitDistance f)^2 ≤
        fieldEnergy f-massEnergy 1 := by
  have hlo := fieldStability_constants_pos.2.2.1
  have hhi := fieldStability_constants_pos.2.2.2.1
  refine ⟨fieldStability_constants_pos.2.2.2.2,?_⟩
  intro f
  by_cases hs : fieldEnergy f-massEnergy 1 < (1/2 : ℝ)
  · calc
      _ ≤ fieldStabilityLowConstant⁻¹ * (fieldOrbitDistance f)^2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ _ := (inv_mul_le_iff₀ hlo).mpr (fieldStability_low f hs)
  · calc
      _ ≤ fieldStabilityHighConstant⁻¹ * (fieldOrbitDistance f)^2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ _ := (inv_mul_le_iff₀ hhi).mpr (fieldStability_high f (le_of_not_gt hs))

private lemma square_infimum_of_nonneg {ι : Type*} [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (sInf (Set.range a))^2 = sInf (Set.range (fun i => (a i)^2)) := by
  have hc : ContinuousWithinAt (fun r : ℝ => r^2) (Set.range a) (sInf (Set.range a)) :=
    (continuous_id.pow 2).continuousWithinAt
  have hm : MonotoneOn (fun r : ℝ => r^2) (Set.range a) := by
    rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ hij
    have hh := mul_self_le_mul_self (ha i) hij
    nlinarith only [hh]
  have hb : BddBelow (Set.range a) := ⟨0,by rintro r ⟨i,rfl⟩; exact ha i⟩
  have hh := MonotoneOn.map_csInf_of_continuousWithinAt hc hm (Set.range_nonempty a) hb
  rw [← Set.range_comp'] at hh
  exact hh

/-- Taking the infimum of the squared distances gives the same stability constant. -/
theorem field_orbital_stability :
    0 < fieldStabilityConstant ∧ ∀ f : L²₃,
      fieldStabilityConstant * sInf (Set.range (fun q : ℝ³ =>
        ‖f-lpTranslation 2 q centeredField‖^2)) ≤ fieldEnergy f-massEnergy 1 := by
  refine ⟨global_field_stability.1,?_⟩
  intro f
  have he : (fieldOrbitDistance f)^2 = sInf (Set.range (fun q : ℝ³ =>
      ‖f-lpTranslation 2 q centeredField‖^2)) := by
    rw [fieldOrbitDistance_eq_infimum]
    exact square_infimum_of_nonneg _ (fun q => norm_nonneg _)
  rw [← he]
  exact global_field_stability.2 f

/-- The corresponding electron statement with squared H¹ distances inside
the real infimum, on exactly the already proved normalized sublevel. -/
theorem electron_orbital_stability_infimum :
    ∃ c : ℝ, 0 < c ∧ ∀ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖^2 = 1 →
      electronEnergy u ≤ massEnergy 1+1 →
      c * sInf (Set.range (fun p : ℝ × ℝ³ =>
        ‖u-orbitAction p centeredMinimizer‖^2)) ≤
        electronEnergy u-massEnergy 1 := by
  obtain ⟨c,hc,hbound⟩ := global_electron_stability
  refine ⟨c,hc,?_⟩
  intro u hm hu
  have he : (h1OrbitDistance centeredMinimizer u)^2 =
      sInf (Set.range (fun p : ℝ × ℝ³ =>
        ‖u-orbitAction p centeredMinimizer‖^2)) := by
    exact square_infimum_of_nonneg _ (fun p => norm_nonneg _)
  rw [← he]
  exact hbound u hm hu

end StrongCoupling.Pekar

end
