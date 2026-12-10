import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import StrongCoupling.Classical.Functional.Polarization
import ExcitationLowerBound.Coherent.Measure.PekarResidualVariational
import StrongCoupling.Analysis.Riesz.Duality
import StrongCoupling.Analysis.Riesz.Interpolation
import StrongCoupling.Analysis.Riesz.Polarization
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Analysis.Spectral.OrthonormalSeries
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.Coercivity
import StrongCoupling.Classical.Functional.Polarization
import StrongCoupling.Spatial.Basic

/-!
# Pekar Residual Reconstruction
-/

section

/-! Actual L¹ and L³ densities of residual-valued H¹ coordinates. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Topology
namespace Spatial.Analysis
private local instance : Fact (1 ≤ (3:ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6:ℝ≥0∞)) := ⟨by norm_num⟩

def pekarScalarDensityLpOne (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    Lp ℝ 1 (volume : Measure Spatial.EuclideanSpace3) :=
  (StrongCoupling.Pekar.memLp_electronDensity_one u).toLp (StrongCoupling.Pekar.electronDensity u)

def pekarScalarDensityLpThree (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    Lp ℝ 3 (volume : Measure Spatial.EuclideanSpace3) :=
  (StrongCoupling.Pekar.memLp_electronDensity_three u).toLp (StrongCoupling.Pekar.electronDensity u)

theorem pekarScalarDensityLpOne_norm (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    ‖pekarScalarDensityLpOne u‖ = ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  have he := eLpNorm_norm_rpow (p := (1:ℝ≥0∞)) (q := (2:ℝ))
    (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (Lp.memLp _).aestronglyMeasurable (by norm_num)
  norm_num [Real.rpow_two] at he
  rw [pekarScalarDensityLpOne,Lp.norm_toLp]
  change (eLpNorm (fun x => ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x‖^2) 1 volume).toReal = _
  rw [he,ENNReal.toReal_pow,← Lp.norm_def]

theorem pekarScalarDensityLpThree_norm (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    ‖pekarScalarDensityLpThree u‖ = ‖StrongCoupling.Analysis.Sobolev.toLpSix u‖^2 := by
  have he := eLpNorm_norm_rpow (p := (3:ℝ≥0∞)) (q := (2:ℝ))
    (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (Lp.memLp _).aestronglyMeasurable (by norm_num)
  norm_num [Real.rpow_two] at he
  rw [pekarScalarDensityLpThree,Lp.norm_toLp]
  change (eLpNorm (fun x => ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x‖^2) 3 volume).toReal = _
  rw [he,ENNReal.toReal_pow,StrongCoupling.Analysis.Sobolev.toLpSix,Lp.norm_toLp]

theorem pekarScalarDensityLpThree_norm_le (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    ‖pekarScalarDensityLpThree u‖ ≤ (4/Real.sqrt 3)^2 * StrongCoupling.Analysis.Sobolev.gradientNorm u ^ 2 := by
  rw [pekarScalarDensityLpThree_norm]
  have hs := pow_le_pow_left₀ (norm_nonneg (StrongCoupling.Analysis.Sobolev.toLpSix u)) (StrongCoupling.Analysis.Sobolev.toLpSix_norm_le u) 2
  simpa only [mul_pow] using hs

theorem pekarResidualDensityLpOne_summable_norm {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Summable (fun j => ‖pekarScalarDensityLpOne (u j)‖) := by
  simpa only [pekarScalarDensityLpOne_norm] using pekarResidualMass_summable u

theorem pekarResidualDensityLpThree_summable_norm {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Summable (fun j => ‖pekarScalarDensityLpThree (u j)‖) :=
  ((pekarResidualKinetic_summable u).mul_left ((4/Real.sqrt 3)^2)).of_nonneg_of_le
    (fun j => norm_nonneg _) (fun j => pekarScalarDensityLpThree_norm_le (u j))

def pekarResidualDensity {I : Type*} (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (x : Spatial.EuclideanSpace3) : ℝ := ∑' j, StrongCoupling.Pekar.electronDensity (u j) x

private theorem pekarResidualDensityLpOne_enorm {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    (∑' j, ‖pekarScalarDensityLpOne (u j)‖ₑ) ≠ ∞ := by
  have he := ENNReal.ofReal_tsum_of_nonneg (fun j => norm_nonneg (pekarScalarDensityLpOne (u j)))
    (pekarResidualDensityLpOne_summable_norm u)
  have hn : (∑' j, ENNReal.ofReal ‖pekarScalarDensityLpOne (u j)‖) ≠ ∞ :=
    he ▸ ENNReal.ofReal_ne_top
  simpa using hn

private theorem pekarResidualDensityLpThree_enorm {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    (∑' j, ‖pekarScalarDensityLpThree (u j)‖ₑ) ≠ ∞ := by
  have he := ENNReal.ofReal_tsum_of_nonneg (fun j => norm_nonneg (pekarScalarDensityLpThree (u j)))
    (pekarResidualDensityLpThree_summable_norm u)
  have hn : (∑' j, ENNReal.ofReal ‖pekarScalarDensityLpThree (u j)‖) ≠ ∞ :=
    he ▸ ENNReal.ofReal_ne_top
  simpa using hn

theorem pekarResidualDensity_memLp_one {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) : MemLp (pekarResidualDensity u) 1 volume := by
  have ha := Lp.coeFn_tsum (pekarResidualDensityLpOne_enorm u)
  have hall : ∀ᵐ x ∂volume, ∀ j : I, pekarScalarDensityLpOne (u j) x = StrongCoupling.Pekar.electronDensity (u j) x :=
    ae_all_iff.mpr (fun j => (StrongCoupling.Pekar.memLp_electronDensity_one (u j)).coeFn_toLp)
  have he : (∑' j, pekarScalarDensityLpOne (u j) : Lp ℝ 1 (volume : Measure Spatial.EuclideanSpace3)) =ᵐ[volume]
      pekarResidualDensity u := by
    filter_upwards [ha,hall] with x hx hj
    rw [hx]
    simp_rw [hj]
    rfl
  exact MemLp.ae_eq he (Lp.memLp _)

theorem pekarResidualDensity_memLp_three {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) : MemLp (pekarResidualDensity u) 3 volume := by
  have ha := Lp.coeFn_tsum (pekarResidualDensityLpThree_enorm u)
  have hall : ∀ᵐ x ∂volume, ∀ j : I, pekarScalarDensityLpThree (u j) x = StrongCoupling.Pekar.electronDensity (u j) x :=
    ae_all_iff.mpr (fun j => (StrongCoupling.Pekar.memLp_electronDensity_three (u j)).coeFn_toLp)
  have he : (∑' j, pekarScalarDensityLpThree (u j) : Lp ℝ 3 (volume : Measure Spatial.EuclideanSpace3)) =ᵐ[volume]
      pekarResidualDensity u := by
    filter_upwards [ha,hall] with x hx hj
    rw [hx]
    simp_rw [hj]
    rfl
  exact MemLp.ae_eq he (Lp.memLp _)

private lemma residualDensitySixFifths_ofReal : ENNReal.ofReal (6/5:ℝ) = (6/5:ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private local instance : Fact (1 ≤ (6/5:ℝ≥0∞)) := ⟨by
  rw [← residualDensitySixFifths_ofReal]
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ 6/5 by norm_num)⟩
private local instance : ENNReal.HolderTriple 3 2 (6/5) := ⟨by
  have h3 : ENNReal.ofReal 3 = (3:ℝ≥0∞) := by norm_num
  have h2 : ENNReal.ofReal 2 = (2:ℝ≥0∞) := by norm_num
  rw [← h3,← h2,← residualDensitySixFifths_ofReal,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 6/5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

def pekarScalarDensityLpSixFifths (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3) :=
  ((StrongCoupling.Pekar.memLp_electronDensity_sixFifths u).ofReal (K := ℂ)).toLp
    (fun x => (StrongCoupling.Pekar.electronDensity u x:ℂ))

theorem pekarScalarDensityLpSixFifths_norm_le (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    ‖pekarScalarDensityLpSixFifths u‖ ≤ Real.sqrt (4/Real.sqrt 3) * ‖u‖^2 := by
  let U := u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  have hD := StrongCoupling.Pekar.memLp_electronDensity_sixFifths u
  have hH := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (p := (3:ℝ≥0∞))
    (q := (2:ℝ≥0∞)) (r := (6/5:ℝ≥0∞))
    (φ := fun x => ‖U x‖) (f := fun x => ‖U x‖) (by norm_num)
  simp only [smul_eq_mul,← pow_two] at hH
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable U),eLpNorm_norm _ (Lp.aestronglyMeasurable U)] at hH
  have hfinite : eLpNorm U 3 volume * eLpNorm U 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (StrongCoupling.Pekar.memLp_three_of_interpolation u).eLpNorm_ne_top (Lp.memLp U).eLpNorm_ne_top
  have hr := ENNReal.toReal_mono hfinite hH
  rw [ENNReal.toReal_mul,← Lp.norm_def U] at hr
  have hthree : (eLpNorm U 3 volume).toReal = ‖StrongCoupling.Pekar.toLpThree u‖ := by
    rw [StrongCoupling.Pekar.toLpThree,Lp.norm_toLp]
  rw [hthree] at hr
  have hcast : eLpNorm (fun x => (StrongCoupling.Pekar.electronDensity u x:ℂ)) (6/5) volume =
      eLpNorm (StrongCoupling.Pekar.electronDensity u) (6/5) volume :=
    eLpNorm_congr_norm_ae hD.ofReal.aestronglyMeasurable hD.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simp))
  rw [pekarScalarDensityLpSixFifths,Lp.norm_toLp,hcast]
  have hmass : ‖U‖ ≤ ‖u‖ := by
    have he := StrongCoupling.Analysis.Sobolev.firstOrder_norm_sq u
    change ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ≤ ‖u‖
    nlinarith [sq_nonneg (StrongCoupling.Analysis.Sobolev.gradientNorm u),norm_nonneg u,norm_nonneg U]
  calc
    _ ≤ ‖StrongCoupling.Pekar.toLpThree u‖ * ‖U‖ := hr
    _ ≤ (Real.sqrt (4/Real.sqrt 3)*‖u‖) * ‖u‖ :=
      mul_le_mul (StrongCoupling.Pekar.toLpThree_norm_le u) hmass (norm_nonneg U)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
    _ = _ := by ring

theorem pekarResidualDensityLpSixFifths_summable_norm {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    Summable (fun j => ‖pekarScalarDensityLpSixFifths (u j)‖) := by
  have hs : Summable (fun j => ‖u j‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  exact (hs.mul_left (Real.sqrt (4/Real.sqrt 3))).of_nonneg_of_le
    (fun j => norm_nonneg _) (fun j => pekarScalarDensityLpSixFifths_norm_le (u j))

private theorem pekarResidualDensityLpSixFifths_enorm {I : Type*}
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    (∑' j, ‖pekarScalarDensityLpSixFifths (u j)‖ₑ) ≠ ∞ := by
  have he := ENNReal.ofReal_tsum_of_nonneg (fun j => norm_nonneg (pekarScalarDensityLpSixFifths (u j)))
    (pekarResidualDensityLpSixFifths_summable_norm u)
  have hn : (∑' j, ENNReal.ofReal ‖pekarScalarDensityLpSixFifths (u j)‖) ≠ ∞ :=
    he ▸ ENNReal.ofReal_ne_top
  simpa using hn

theorem pekarResidualDensityLpSixFifths_ae {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    (∑' j, pekarScalarDensityLpSixFifths (u j) : Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3)) =ᵐ[volume]
      fun x => (pekarResidualDensity u x:ℂ) := by
  have ha := Lp.coeFn_tsum (pekarResidualDensityLpSixFifths_enorm u)
  have hall : ∀ᵐ x ∂volume, ∀ j : I,
      pekarScalarDensityLpSixFifths (u j) x = (StrongCoupling.Pekar.electronDensity (u j) x:ℂ) :=
    ae_all_iff.mpr (fun j => ((StrongCoupling.Pekar.memLp_electronDensity_sixFifths (u j)).ofReal (K := ℂ)).coeFn_toLp)
  filter_upwards [ha,hall] with x hx hj
  rw [hx]
  simp_rw [hj]
  rw [← Complex.ofReal_tsum]
  rfl

private theorem rieszDual_pekarScalarDensityLpSixFifths (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    StrongCoupling.Analysis.Riesz.dualSobolevOperator (pekarScalarDensityLpSixFifths u) = StrongCoupling.Pekar.optimalField u :=
  (StrongCoupling.Pekar.optimalField_eq_densityValue u).symm

/-- The residual field series is exactly I1 of the actual nonnegative
pointwise density, not an independently assumed vector interaction. -/
theorem pekarResidualDensityField_eq_riesz {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    StrongCoupling.Analysis.Riesz.densityValue (pekarResidualDensity u) (pekarResidualDensity_memLp_one u)
      (pekarResidualDensity_memLp_three u) = pekarResidualDensityField u := by
  have hD := (StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one u)
    (pekarResidualDensity_memLp_three u)).ofReal (K := ℂ)
  have hclass : (∑' j, pekarScalarDensityLpSixFifths (u j)) =
      hD.toLp (fun x => (pekarResidualDensity u x:ℂ)) := by
    apply Lp.ext
    exact (pekarResidualDensityLpSixFifths_ae u).trans hD.coeFn_toLp.symm
  have hs : HasSum (fun j => StrongCoupling.Pekar.optimalField (u j))
      (StrongCoupling.Analysis.Riesz.dualSobolevOperator (∑' j, pekarScalarDensityLpSixFifths (u j))) := by
    have he := ((pekarResidualDensityLpSixFifths_summable_norm u).of_norm.hasSum).mapL
      StrongCoupling.Analysis.Riesz.dualSobolevOperator
    simpa only [rieszDual_pekarScalarDensityLpSixFifths] using he
  unfold StrongCoupling.Analysis.Riesz.densityValue
  rw [← hclass]
  exact hs.unique (pekarResidualDensityField_hasSum u)

/-- The source variational inequality with the actual I1 density. -/
theorem pekarResidualDensity_variational_lower_bound {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (η : Spatial.OnePhonon) :
    sInf ((fun v : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => StrongCoupling.Pekar.jointEnergy v η) '' pekarNormalizedSet) *
        pekarResidualMassSq u ≤
      pekarResidualKineticEnergy u - 2*(⟪η,StrongCoupling.Analysis.Riesz.densityValue (pekarResidualDensity u)
        (pekarResidualDensity_memLp_one u) (pekarResidualDensity_memLp_three u)⟫_ℂ).re +
          ‖η‖^2 * pekarResidualMassSq u := by
  rw [pekarResidualDensityField_eq_riesz]
  exact pekarResidual_variational_lower_bound u η

theorem pekarResidualDensity_absolute_interaction {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) (η : Spatial.OnePhonon) :
    2*‖⟪η,StrongCoupling.Analysis.Riesz.densityValue (pekarResidualDensity u)
      (pekarResidualDensity_memLp_one u) (pekarResidualDensity_memLp_three u)⟫_ℂ‖ ≤
      ‖η‖^2 * pekarResidualMassSq u + StrongCoupling.Pekar.coercivityConstant/2 *
        (pekarResidualMassSq u+pekarResidualKineticEnergy u) := by
  rw [pekarResidualDensityField_eq_riesz]
  exact pekarResidual_absolute_interaction u η

/-- A common full-measure set carries the genuine nonnegative density
series, not merely the totalized real tsum. -/
theorem pekarResidualDensity_hasSum_ae {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ∀ᵐ x ∂volume, HasSum (fun j => StrongCoupling.Pekar.electronDensity (u j) x) (pekarResidualDensity u x) := by
  have ha := Lp.hasSum_coeFn_tsum (pekarResidualDensityLpOne_enorm u)
  have hall : ∀ᵐ x ∂volume, ∀ j : I, pekarScalarDensityLpOne (u j) x = StrongCoupling.Pekar.electronDensity (u j) x :=
    ae_all_iff.mpr (fun j => (StrongCoupling.Pekar.memLp_electronDensity_one (u j)).coeFn_toLp)
  filter_upwards [ha,hall] with x hx hj
  change HasSum (fun j => StrongCoupling.Pekar.electronDensity (u j) x) (∑' j, StrongCoupling.Pekar.electronDensity (u j) x)
  have hs : Summable (fun j => StrongCoupling.Pekar.electronDensity (u j) x) := by
    simpa only [hj] using hx.summable
  exact hs.hasSum

private theorem scalarDensity_integral (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    (∫ x, StrongCoupling.Pekar.electronDensity u x ∂volume) = ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  let U := u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  have hf : (fun x : Spatial.EuclideanSpace3 => StrongCoupling.Pekar.electronDensity u x) =
      fun x => (⟪U x,U x⟫_ℂ).re := by
    funext x
    unfold StrongCoupling.Pekar.electronDensity StrongCoupling.Pekar.density
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
  rw [hf]
  calc
    _ = (∫ x : Spatial.EuclideanSpace3, ⟪U x,U x⟫_ℂ ∂volume).re :=
      integral_re (𝕜 := ℂ) (L2.integrable_inner _ _)
    _ = (⟪U,U⟫_ℂ).re := congrArg Complex.re (L2.inner_def _ _).symm
    _ = _ := by rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]

/-- Exact mass of the actual residual density. -/
theorem pekarResidualDensity_integral {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    (∫ x, pekarResidualDensity u x ∂volume) = pekarResidualMassSq u := by
  have heach (j : I) : (∫⁻ x, ‖StrongCoupling.Pekar.electronDensity (u j) x‖ₑ ∂volume) =
      ‖pekarScalarDensityLpOne (u j)‖ₑ := by
    rw [Lp.eNorm_def]
    change (∫⁻ x, ‖StrongCoupling.Pekar.electronDensity (u j) x‖ₑ ∂volume) =
      eLpNorm ((StrongCoupling.Pekar.memLp_electronDensity_one (u j)).toLp (StrongCoupling.Pekar.electronDensity (u j))) 1 volume
    rw [eLpNorm_congr_ae (StrongCoupling.Pekar.memLp_electronDensity_one (u j)).coeFn_toLp,
      eLpNorm_one_eq_lintegral_eNorm (StrongCoupling.Pekar.memLp_electronDensity_one (u j)).aestronglyMeasurable]
  have hfinite : (∑' j, ∫⁻ x, ‖StrongCoupling.Pekar.electronDensity (u j) x‖ₑ ∂volume) ≠ ∞ := by
    simpa only [heach] using pekarResidualDensityLpOne_enorm u
  unfold pekarResidualDensity
  rw [integral_tsum (fun j => (StrongCoupling.Pekar.memLp_electronDensity_one (u j)).aestronglyMeasurable) hfinite]
  simp only [scalarDensity_integral,pekarResidualMassSq]

/-- The exact source L³ density estimate, with the sum of scalar kinetic energies. -/
theorem pekarResidualDensityLpThree_norm_le {I : Type*} [Countable I]
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ‖(pekarResidualDensity_memLp_three u).toLp (pekarResidualDensity u)‖ ≤
      (4/Real.sqrt 3)^2 * pekarResidualKineticEnergy u := by
  have ha := Lp.coeFn_tsum (pekarResidualDensityLpThree_enorm u)
  have hall : ∀ᵐ x ∂volume, ∀ j : I, pekarScalarDensityLpThree (u j) x =
      StrongCoupling.Pekar.electronDensity (u j) x :=
    ae_all_iff.mpr (fun j => (StrongCoupling.Pekar.memLp_electronDensity_three (u j)).coeFn_toLp)
  have hc : (pekarResidualDensity_memLp_three u).toLp (pekarResidualDensity u) =
      ∑' j, pekarScalarDensityLpThree (u j) := by
    apply Lp.ext
    filter_upwards [(pekarResidualDensity_memLp_three u).coeFn_toLp,ha,hall] with x hx ht hj
    rw [hx,ht]
    simp_rw [hj]
    rfl
  rw [hc]
  calc
    _ ≤ ∑' j, ‖pekarScalarDensityLpThree (u j)‖ :=
      norm_tsum_le_tsum_norm (pekarResidualDensityLpThree_summable_norm u)
    _ ≤ ∑' j, (4/Real.sqrt 3)^2 * StrongCoupling.Analysis.Sobolev.gradientNorm (u j)^2 :=
      (pekarResidualDensityLpThree_summable_norm u).tsum_le_tsum
        (fun j => pekarScalarDensityLpThree_norm_le (u j))
        ((pekarResidualKinetic_summable u).mul_left _)
    _ = _ := tsum_mul_left

end Spatial.Analysis

end
end

section

/-! Reconstruction of the actual residual electron vector from its H¹ coefficients. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
variable {I R : Type*} [Countable I] [NormedAddCommGroup R]
  [InnerProductSpace ℂ R] [CompleteSpace R]

def pekarResidualVector (e : I → R) (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (x : Spatial.EuclideanSpace3) : R :=
  ∑' j, (u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x • e j

/-- The coefficient density is the squared norm of the actual Hilbert vector. -/
theorem pekarResidualVector_norm_sq_ae {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    ∀ᵐ x ∂volume, ‖pekarResidualVector e u x‖^2 = pekarResidualDensity u x := by
  filter_upwards [pekarResidualDensity_hasSum_ae u] with x hx
  exact StrongCoupling.Analysis.Spectral.norm_orthonormalSeries_sq he _ hx.summable

private theorem orthonormalSeries_aestronglyMeasurable {e : I → R}
    (he : Orthonormal ℂ e) (a : I → Spatial.EuclideanSpace3 → ℂ)
    (ha : ∀ j, AEStronglyMeasurable (a j) volume)
    (hs : ∀ᵐ x ∂volume, Summable (fun j => ‖a j x‖^2)) :
    AEStronglyMeasurable (fun x => ∑' j, a j x • e j) volume := by
  classical
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset I))
    (f := fun s x => ∑ j ∈ s, a j x • e j)
  · intro s
    exact Finset.aestronglyMeasurable_fun_sum _ (fun j _ => (ha j).smul_const (e j))
  · filter_upwards [hs] with x hx
    exact (StrongCoupling.Analysis.Spectral.summable_orthonormalSeries he _ hx).hasSum

/-- Reconstruction uses an almost everywhere limit of measurable finite sums. -/
theorem pekarResidualVector_aestronglyMeasurable {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    AEStronglyMeasurable (pekarResidualVector e u) volume := by
  apply orthonormalSeries_aestronglyMeasurable he
    (fun j x => (u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)
    (fun j => (Lp.memLp ((u j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).aestronglyMeasurable)
  filter_upwards [pekarResidualDensity_hasSum_ae u] with x hx
  exact hx.summable

/-- The reconstructed electron vector lies in the original Bochner L² space. -/
theorem pekarResidualVector_memLp {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    MemLp (pekarResidualVector e u) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (pekarResidualVector_aestronglyMeasurable he u)).mpr
  exact (memLp_one_iff_integrable.mp (pekarResidualDensity_memLp_one u)).congr
    (Filter.EventuallyEq.symm (pekarResidualVector_norm_sq_ae he u))

/-- Changing the residual orthonormal basis preserves the actual density
whenever both coordinate reconstructions represent the same vector. -/
theorem pekarResidualDensity_eq_ae_of_vector_eq {e f : I → R}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (u v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (h : pekarResidualVector e u =ᵐ[volume] pekarResidualVector f v) :
    pekarResidualDensity u =ᵐ[volume] pekarResidualDensity v := by
  filter_upwards [pekarResidualVector_norm_sq_ae he u,
    pekarResidualVector_norm_sq_ae hf v,h] with x hu hv hx
  rw [← hu,← hv,hx]

/-- Exact integral mass of the reconstructed physical electron vector. -/
theorem pekarResidualVector_integral_norm_sq {e : I → R} (he : Orthonormal ℂ e)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    (∫ x, ‖pekarResidualVector e u x‖^2 ∂volume) = pekarResidualMassSq u := by
  rw [integral_congr_ae (pekarResidualVector_norm_sq_ae he u)]
  exact pekarResidualDensity_integral u

/-- The Riesz field depends only on the actual residual vector, even when
its two countable coordinate systems have different index types. -/
theorem pekarResidualDensityField_eq_of_vector_eq {J : Type*} [Countable J]
    {e : I → R} {f : J → R} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (u : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (v : lp (fun _ : J => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2)
    (h : pekarResidualVector e u =ᵐ[volume] pekarResidualVector f v) :
    pekarResidualDensityField u = pekarResidualDensityField v := by
  have hd : pekarResidualDensity u =ᵐ[volume] pekarResidualDensity v := by
    filter_upwards [pekarResidualVector_norm_sq_ae he u,
      pekarResidualVector_norm_sq_ae hf v,h] with x hu hv hx
    rw [← hu,← hv,hx]
  rw [← pekarResidualDensityField_eq_riesz u,← pekarResidualDensityField_eq_riesz v]
  unfold StrongCoupling.Analysis.Riesz.densityValue
  apply congrArg StrongCoupling.Analysis.Riesz.dualSobolevOperator
  apply Lp.ext
  filter_upwards [((StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one u)
    (pekarResidualDensity_memLp_three u)).ofReal (K := ℂ)).coeFn_toLp,
    ((StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three (pekarResidualDensity_memLp_one v)
    (pekarResidualDensity_memLp_three v)).ofReal (K := ℂ)).coeFn_toLp,hd] with x hu hv hx
  exact hu.trans ((congrArg (fun r : ℝ => (r : ℂ)) hx).trans hv.symm)

end Spatial.Analysis

end
end
