module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Coercivity
public import StrongCoupling.Classical.Functional.Continuity
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Functional.Scaling
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Stability.Global
public import StrongCoupling.Spatial.Basic

@[expose] public section

/-!
# Pekar Residual Variational
-/

section

/-! A countable dense core of the exact normalized original H¹ constraint,
using mathlib separability of the ambient L² graph carrier. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis

def pekarNormalizedSet : Set (StrongCoupling.Analysis.Sobolev.WeakSpace 1) :=
  {u | ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1}

theorem exists_countable_dense_pekarNormalizedSet :
    ∃ D : Set (StrongCoupling.Analysis.Sobolev.WeakSpace 1), D.Countable ∧
      D ⊆ pekarNormalizedSet ∧ pekarNormalizedSet ⊆ closure D := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : IsSeparable (volume : Measure Spatial.EuclideanSpace3) := inferInstance
  have : SecondCountableTopology Spatial.OnePhonon := inferInstance
  have : SecondCountableTopology (StrongCoupling.Analysis.Sobolev.Ambient 1) := inferInstance
  have : SecondCountableTopology (StrongCoupling.Analysis.Sobolev.WeakSpace 1) := inferInstance
  exact TopologicalSpace.exists_countable_dense_subset pekarNormalizedSet

end Spatial.Analysis

end
end

section

/-! The exact classical normalized-electron infimum can be taken over a
countable dense original H¹ core. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem continuous_pekarJointEnergy_fixedField (η : Spatial.OnePhonon) :
    Continuous (fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) := by
  have h : Continuous (fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 =>
      StrongCoupling.Pekar.electronEnergy u + ‖η - StrongCoupling.Pekar.optimalField u‖ ^ 2) :=
    StrongCoupling.Pekar.continuous_electronEnergy.add
      ((continuous_const.sub StrongCoupling.Pekar.continuous_optimalField).norm.pow 2)
  simpa only [StrongCoupling.Pekar.jointEnergy_eq_add_sq] using h

/-- A countable set of genuine normalized complex H¹ vectors computes the
literal original field-energy infimum for every field simultaneously. -/
theorem exists_countable_pekar_variational_core :
    ∃ D : Set (StrongCoupling.Analysis.Sobolev.WeakSpace 1), D.Countable ∧ D ⊆ pekarNormalizedSet ∧
      ∀ η : Spatial.OnePhonon,
        sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' D) =
          sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' pekarNormalizedSet) := by
  obtain ⟨D, hDc, hDS, hDense⟩ := exists_countable_dense_pekarNormalizedSet
  refine ⟨D, hDc, hDS, ?_⟩
  have hDne : D.Nonempty := by
    by_contra h
    have hE : D = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hψ : StrongCoupling.Pekar.centeredMinimizer ∈ pekarNormalizedSet := StrongCoupling.Pekar.centeredMinimizer_mass
    have := hDense hψ
    simp [hE] at this
  intro η
  let G : StrongCoupling.Analysis.Sobolev.WeakSpace 1 → ℝ := fun u => StrongCoupling.Pekar.jointEnergy u η
  let S := pekarNormalizedSet
  have hbdS : BddBelow (G '' S) := StrongCoupling.Pekar.bddBelow_jointEnergy_values η
  have hSval : (G '' S).Nonempty := StrongCoupling.Pekar.jointEnergy_values_nonempty η
  have hbdD : BddBelow (G '' D) := by
    obtain ⟨b, hb⟩ := hbdS
    refine ⟨b, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    exact hb ⟨u, hDS hu, rfl⟩
  have hDval : (G '' D).Nonempty := hDne.image G
  have hclosed : IsClosed {u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 | sInf (G '' D) ≤ G u} :=
    isClosed_Ici.preimage (continuous_pekarJointEnergy_fixedField η)
  have hDsub : D ⊆ {u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 | sInf (G '' D) ≤ G u} := by
    intro u hu
    exact csInf_le hbdD ⟨u, hu, rfl⟩
  have hSsub : S ⊆ {u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 | sInf (G '' D) ≤ G u} :=
    hDense.trans (closure_minimal hDsub hclosed)
  apply le_antisymm
  · apply le_csInf hSval
    rintro y ⟨u, hu, rfl⟩
    exact hSsub hu
  · apply le_csInf hDval
    rintro y ⟨u, hu, rfl⟩
    exact csInf_le hbdS ⟨u, hDS hu, rfl⟩

end Spatial.Analysis

end
end

section

/-! Borel measurability of the literal classical field-energy infimum. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

local instance : MeasurableSpace Spatial.OnePhonon := borel _
local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

theorem continuous_pekarJointEnergy_field (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    Continuous (fun η : Spatial.OnePhonon => StrongCoupling.Pekar.jointEnergy u η) := by
  have h : Continuous (fun η : Spatial.OnePhonon =>
      StrongCoupling.Pekar.electronEnergy u + ‖η - StrongCoupling.Pekar.optimalField u‖ ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).norm.pow 2)
  simpa only [StrongCoupling.Pekar.jointEnergy_eq_add_sq] using h

theorem measurable_pekarJointEnergy_infimum :
    Measurable (fun η : Spatial.OnePhonon =>
      sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' pekarNormalizedSet)) := by
  obtain ⟨D, hDc, -, hD⟩ := exists_countable_pekar_variational_core
  have hm : Measurable (fun η : Spatial.OnePhonon =>
      sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' D)) :=
    Measurable.sInf hDc (fun u _ => (continuous_pekarJointEnergy_field u).measurable)
  have heq : (fun η : Spatial.OnePhonon =>
      sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' pekarNormalizedSet)) =
      (fun η : Spatial.OnePhonon =>
        sInf ((fun u : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy u η) '' D)) := by
    funext η
    exact (hD η).symm
  rw [heq]
  exact hm

end Spatial.Analysis

end
end

section

/-! The residual-valued variational inequality, developed in the source's
square-summable scalar H¹ coordinates. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal Topology
namespace Spatial.Analysis

/-- The defining scalar variational bound without a normalization premise.
The zero-mass case uses uniqueness of the original weak derivatives. -/
theorem pekarJointEnergy_unnormalized_lower_bound (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : Spatial.OnePhonon) :
    sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v η) '' pekarNormalizedSet) *
        ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 ≤
      StrongCoupling.Analysis.Sobolev.gradientNorm u ^ 2 - 2*(⟪η,StrongCoupling.Pekar.optimalField u⟫_ℂ).re +
        ‖η‖^2 * ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  by_cases hz : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖=0
  · have hu : u=0 := StrongCoupling.Analysis.Sobolev.weakSpace_zero_of_zeroth_zero u (norm_eq_zero.mp hz)
    have hg : StrongCoupling.Analysis.Sobolev.gradientNorm u ^ 2=0 := by
      rw [hu]
      have h := StrongCoupling.Analysis.Sobolev.gradientNorm_real_smul_sq 0 (0 : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
      simpa only [zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using h
    rw [hz,hg,hu,StrongCoupling.Pekar.optimalField_zero,inner_zero_right]
    simp
  · let c : ℝ := ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖⁻¹
    have hc : 0 < c := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    have hcunit : c^2 * ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2=1 := by
      dsimp [c]
      rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hz)]
    have hm : c • u ∈ pekarNormalizedSet := by
      change ‖c • u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2=1
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      exact hcunit
    have hvar := csInf_le (StrongCoupling.Pekar.bddBelow_jointEnergy_values η) ⟨c • u,hm,rfl⟩
    have hscale : StrongCoupling.Pekar.jointEnergy (c • u) η =
        c^2 * (StrongCoupling.Analysis.Sobolev.gradientNorm u ^ 2-2*(⟪η,StrongCoupling.Pekar.optimalField u⟫_ℂ).re) + ‖η‖^2 := by
      rw [StrongCoupling.Pekar.jointEnergy_eq]
      rw [StrongCoupling.Analysis.Sobolev.gradientNorm_real_smul_sq,StrongCoupling.Pekar.optimalField_real_smul,inner_smul_right]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    change sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v η) '' pekarNormalizedSet) ≤
      StrongCoupling.Pekar.jointEnergy (c • u) η at hvar
    rw [hscale] at hvar
    have hsub : sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v η) '' pekarNormalizedSet) - ‖η‖^2 ≤
        c^2 * (StrongCoupling.Analysis.Sobolev.gradientNorm u ^ 2-2*(⟪η,StrongCoupling.Pekar.optimalField u⟫_ℂ).re) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖)
    rw [← mul_assoc,mul_comm (‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2) (c^2),hcunit,one_mul] at hmul
    nlinarith only [hmul]

/-- Absolute summability of the actual Riesz density fields of a residual
H¹ Hilbert sum; this precedes all infinite potential-pairing manipulations. -/
theorem pekarResidualDensityField_summable_norm {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Summable (fun j => ‖StrongCoupling.Pekar.optimalField (u j)‖) := by
  have hs : Summable (fun j => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  exact (hs.mul_left StrongCoupling.Pekar.densityMapConstant).of_nonneg_of_le
    (fun j => norm_nonneg _) (fun j => StrongCoupling.Pekar.norm_optimalField_le_quadratic (u j))

def pekarResidualDensityField {I : Type*} (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Spatial.OnePhonon := ∑' j, StrongCoupling.Pekar.optimalField (u j)

theorem pekarResidualDensityField_hasSum {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    HasSum (fun j => StrongCoupling.Pekar.optimalField (u j)) (pekarResidualDensityField u) :=
  (pekarResidualDensityField_summable_norm u).of_norm.hasSum

theorem pekarResidualMass_summable {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Summable (fun j => ‖(u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2) := by
  have hs : Summable (fun j => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  apply hs.of_nonneg_of_le (fun j => sq_nonneg _)
  intro j
  have he := StrongCoupling.Analysis.Sobolev.firstOrder_norm_sq (u j)
  nlinarith [sq_nonneg (StrongCoupling.Analysis.Sobolev.gradientNorm (u j))]

theorem pekarResidualKinetic_summable {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Summable (fun j => StrongCoupling.Analysis.Sobolev.gradientNorm (u j)^2) := by
  have hs : Summable (fun j => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  apply hs.of_nonneg_of_le (fun j => sq_nonneg _)
  intro j
  have he := StrongCoupling.Analysis.Sobolev.firstOrder_norm_sq (u j)
  nlinarith [sq_nonneg ‖(u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖]

def pekarResidualMassSq {I : Type*} (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) : ℝ :=
  ∑' j, ‖(u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2

def pekarResidualKineticEnergy {I : Type*} (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) : ℝ :=
  ∑' j, StrongCoupling.Analysis.Sobolev.gradientNorm (u j)^2

theorem pekarResidualDensityField_pairing_hasSum {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (η : Spatial.OnePhonon) :
    HasSum (fun j => (⟪η,StrongCoupling.Pekar.optimalField (u j)⟫_ℂ).re)
      (⟪η,pekarResidualDensityField u⟫_ℂ).re := by
  have hc := (pekarResidualDensityField_hasSum u).mapL (innerSL ℂ η)
  have hr := hc.mapL Complex.reCLM
  exact hr

/-- The residual-valued variational inequality in the exact scalar H¹
coordinates. Identification with the pointwise vector density follows below. -/
theorem pekarResidual_variational_lower_bound {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (η : Spatial.OnePhonon) :
    sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v η) '' pekarNormalizedSet) *
        pekarResidualMassSq u ≤
      pekarResidualKineticEnergy u - 2*(⟪η,pekarResidualDensityField u⟫_ℂ).re +
        ‖η‖^2 * pekarResidualMassSq u := by
  have hm := (pekarResidualMass_summable u).hasSum
  have hk := (pekarResidualKinetic_summable u).hasSum
  have hp := pekarResidualDensityField_pairing_hasSum u η
  have henergy := (hk.sub (hp.mul_left 2)).add (hm.mul_left (‖η‖^2))
  have hleft := hm.mul_left
    (sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v η) '' pekarNormalizedSet))
  have he := hasSum_le (fun j => pekarJointEnergy_unnormalized_lower_bound (u j) η) hleft henergy
  exact he

private theorem density_interaction_scalar_bound (d a b f q : ℝ)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hq : q^2 ≤ d*a^3*b) :
    2*f*q ≤ f^2*a^2 + d/2*(a^2+b^2) := by
  by_cases hz : a=0
  · subst a
    have hq0 : q=0 := by nlinarith [hq,sq_nonneg q]
    rw [hq0]
    nlinarith [mul_nonneg hd (sq_nonneg b)]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    have hpos := mul_nonneg (show 0 ≤ d*a^2/2 by positivity) (sq_nonneg (a-b))
    have hsq := sq_nonneg (f*a^2-q)
    have hscaled : (2*f*q)*a^2 ≤ (f^2*a^2+d/2*(a^2+b^2))*a^2 := by
      nlinarith only [hq,hpos,hsq]
    by_contra h
    have hgt := mul_lt_mul_of_pos_right (lt_of_not_ge h) (sq_pos_of_pos hap)
    exact (not_lt_of_ge hscaled) hgt

/-- Exact scalar absolute interaction bound, homogeneous in the electron. -/
theorem pekarDensityField_absolute_interaction (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : Spatial.OnePhonon) :
    2*‖⟪η,StrongCoupling.Pekar.optimalField u⟫_ℂ‖ ≤
      ‖η‖^2 * ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 +
        StrongCoupling.Pekar.coercivityConstant/2 *
          (‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm u ^ 2) := by
  calc
    _ ≤ 2*‖η‖*‖StrongCoupling.Pekar.optimalField u‖ := by
      nlinarith [norm_inner_le_norm (𝕜 := ℂ) η (StrongCoupling.Pekar.optimalField u)]
    _ ≤ _ := density_interaction_scalar_bound _ _ _ _ _
      StrongCoupling.Pekar.coercivityConstant_pos.le (norm_nonneg _) (StrongCoupling.Pekar.norm_optimalField_sq_le u)

/-- Exact vector interaction bound, with d=C_S³ and no normalized-mass premise. -/
theorem pekarResidual_absolute_interaction {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (η : Spatial.OnePhonon) :
    2*‖⟪η,pekarResidualDensityField u⟫_ℂ‖ ≤
      ‖η‖^2 * pekarResidualMassSq u + StrongCoupling.Pekar.coercivityConstant/2 *
        (pekarResidualMassSq u+pekarResidualKineticEnergy u) := by
  have hn : Summable (fun j => ‖⟪η,StrongCoupling.Pekar.optimalField (u j)⟫_ℂ‖) :=
    ((pekarResidualDensityField_summable_norm u).mul_left ‖η‖).of_nonneg_of_le
      (fun j => norm_nonneg _) (fun j => norm_inner_le_norm _ _)
  have hm := (pekarResidualMass_summable u).hasSum
  have hk := (pekarResidualKinetic_summable u).hasSum
  have hright := (hm.mul_left (‖η‖^2)).add ((hm.add hk).mul_left (StrongCoupling.Pekar.coercivityConstant/2))
  have hleft := hn.hasSum.mul_left 2
  have hb := hasSum_le (fun j => pekarDensityField_absolute_interaction (u j) η) hleft hright
  have hp : HasSum (fun j => ⟪η,StrongCoupling.Pekar.optimalField (u j)⟫_ℂ)
      ⟪η,pekarResidualDensityField u⟫_ℂ :=
    (pekarResidualDensityField_hasSum u).mapL (innerSL ℂ η)
  calc
    _ = 2*‖∑' j, ⟪η,StrongCoupling.Pekar.optimalField (u j)⟫_ℂ‖ := by rw [hp.tsum_eq]
    _ ≤ 2*∑' j, ‖⟪η,StrongCoupling.Pekar.optimalField (u j)⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (by norm_num)
    _ ≤ _ := hb

end Spatial.Analysis

end
end
