import Mathlib.Analysis.InnerProductSpace.Trace
import ExcitationLowerBound.Center.Geometry.PekarDensityWordDifferentiation
import ExcitationLowerBound.Gaussian.Kernel.ProductUnitaryDensityMarginal
import ExcitationLowerBound.Ground.Displacement.CenterLiftGaussianThirdMoment
import ExcitationLowerBound.Ground.Displacement.RealGaussianMomentRatios
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Centered Score Gaussian Alpha Error
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem spatial_single_power_product (q : Spatial.EuclideanSpace3) (j : Fin 3) (n : ℕ) :
    (∏ k : Fin 3, (q k)^(Function.update (fun _ => 0) j n k)) = (q j)^n := by
  classical
  have he : (fun k : Fin 3 => (q k)^(Function.update (fun _ => 0) j n k)) =
      Function.update (fun _ => (1:ℝ)) j ((q j)^n) := by
    funext k
    by_cases hk : k=j
    · subst k; simp only [Function.update_self]
    · simp only [Function.update_of_ne hk,pow_zero]
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ j)]
  simp only [Finset.prod_const_one,mul_one]

theorem centerGaussianEvenMonomial_single (s : ℝ) (j : Fin 3) (q : Spatial.EuclideanSpace3) :
    centerGaussianEvenMonomial s (Function.update (fun _ => 0) j 1) q =
      (q j)^2*centerLiftGaussian s q^2 := by
  unfold centerGaussianEvenMonomial
  have hp : (∏ k : Fin 3, (q k)^(2*Function.update (fun _ => 0) j 1 k)) = (q j)^2 := by
    calc
      _ = ∏ k : Fin 3, (q k)^(Function.update (fun _ => 0) j 2 k) := by
        apply Finset.prod_congr rfl
        intro k _
        congr 1
        by_cases hk : k=j
        · subst k; simp only [Function.update_self]
        · simp only [Function.update_of_ne hk,mul_zero]
      _ = _ := spatial_single_power_product q j 2
  rw [hp]

theorem centerLiftGaussian_coordinate_square (s : ℝ) (hs : 0 < s) (j : Fin 3) :
    Integrable (fun q : Spatial.EuclideanSpace3 => (q j)^2*centerLiftGaussian s q^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, (q j)^2*centerLiftGaussian s q^2) = s/2 := by
  have hi := centerGaussianEvenMonomial_integrable s hs (Function.update (fun _ => 0) j 1)
  have hv : centerGaussianEvenMoment s (Function.update (fun _ => 0) j 1)=s/2 := by
    simpa only [Nat.mul_zero,Nat.cast_zero,zero_add,one_mul,
      centerGaussianEvenMoment_zero s hs,mul_one] using centerGaussianEvenMoment_succ s hs (fun _ => 0) j
  refine ⟨hi.congr (ae_of_all _ (centerGaussianEvenMonomial_single s j)),?_⟩
  calc
    _ = centerGaussianEvenMoment s (Function.update (fun _ => 0) j 1) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun q => (centerGaussianEvenMonomial_single s j q).symm)
    _ = s/2 := hv

theorem spatial_two_linear_product (q : Spatial.EuclideanSpace3) (i j : Fin 3) (hij : i ≠ j) :
    (∏ k : Fin 3, (q k)^(if k=i then 1 else if k=j then 1 else 0)) = q i*q j := by
  classical
  let f : Fin 3 → ℝ := fun k => (q k)^(if k=i then 1 else if k=j then 1 else 0)
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩
  have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, f k) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp only [f,ite_eq_right hki,ite_eq_right hkj,pow_zero]
  change (∏ k : Fin 3, f k)=_
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f hj,hrest]
  simp [f,Ne.symm hij]

theorem centerLiftGaussian_coordinate_cross (s : ℝ) (hs : 0 < s) (i j : Fin 3) (hij : i ≠ j) :
    Integrable (fun q : Spatial.EuclideanSpace3 => q i*q j*centerLiftGaussian s q^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, q i*q j*centerLiftGaussian s q^2)=0 := by
  classical
  let m : Fin 3 → ℕ := fun k => if k=i then 1 else if k=j then 1 else 0
  have hprod (q : Spatial.EuclideanSpace3) : (∏ k : Fin 3, (q k)^(m k))=q i*q j :=
    spatial_two_linear_product q i j hij
  have hline : (∫ x : ℝ, x*Real.exp (-x^2/s))=0 := by
    have h := realGaussian_first_moment_integral s⁻¹
    have he (x : ℝ) : -(s⁻¹)*x^2 = -x^2/s := by ring
    simp_rw [he] at h
    exact h
  have hzero : (∏ k : Fin 3, ∫ x : ℝ, x^(m k)*Real.exp (-x^2/s))=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa only [m,ite_eq_left rfl,pow_one] using hline
  refine ⟨(centerLiftGaussian_monomial_integrable s hs m).congr
    (ae_of_all _ (fun q => congrArg (fun r : ℝ => r*centerLiftGaussian s q^2) (hprod q))),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, (∏ k : Fin 3, (q k)^(m k))*centerLiftGaussian s q^2 :=
      integral_congr_ae (ae_of_all _ (fun q => congrArg (fun r : ℝ => r*centerLiftGaussian s q^2) (hprod q).symm))
    _ = _ := centerLiftGaussian_monomial_integral s hs m
    _ = 0 := by rw [hzero,mul_zero]

theorem centerLiftGaussian_covariance (s : ℝ) (hs : 0 < s) (i j : Fin 3) :
    Integrable (fun q : Spatial.EuclideanSpace3 => q i*q j*centerLiftGaussian s q^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, q i*q j*centerLiftGaussian s q^2)=if i=j then s/2 else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    simpa only [←pow_two,ite_eq_left rfl,ite_true] using centerLiftGaussian_coordinate_square s hs i
  · simpa only [ite_eq_right hij] using centerLiftGaussian_coordinate_cross s hs i j hij

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Spatial.Analysis

theorem spatial_trace_adjoint_comp (A : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3) :
    LinearMap.trace ℝ Spatial.EuclideanSpace3 (A.adjoint.comp A).toLinearMap =
      ∑ j : Fin 3, ‖A (momentumAxis j)‖^2 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) j,
    A.adjoint (A ((EuclideanSpace.basisFun (Fin 3) ℝ) j))⟫_ℝ = _
  have hb : (EuclideanSpace.basisFun (Fin 3) ℝ) j=momentumAxis j := by
    simp only [EuclideanSpace.basisFun_apply,momentumAxis]
  rw [hb,ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem spatial_linear_norm_sq_expansion
    (A : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) :
    ‖A q‖^2 = ∑ j : Fin 3, ∑ k : Fin 3, q j*q k*⟪A (momentumAxis j),A (momentumAxis k)⟫_ℝ := by
  have hA : A q = ∑ j : Fin 3, q j • A (momentumAxis j) := by
    calc
      _ = A (∑ j : Fin 3, q j • momentumAxis j) := congrArg A (spatialAxis_expansion q).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  rw [hA,← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm (A (momentumAxis k)) (A (momentumAxis j))]
  ring

theorem centerLiftGaussian_linear_second_moment (s : ℝ) (hs : 0 < s)
    (A : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3) :
    Integrable (fun q : Spatial.EuclideanSpace3 => ‖A q‖^2*centerLiftGaussian s q^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖A q‖^2*centerLiftGaussian s q^2) =
        (s/2)*LinearMap.trace ℝ Spatial.EuclideanSpace3 (A.adjoint.comp A).toLinearMap := by
  let F : Fin 3 → Fin 3 → Spatial.EuclideanSpace3 → ℝ := fun j k q =>
    ⟪A (momentumAxis j),A (momentumAxis k)⟫_ℝ*(q j*q k*centerLiftGaussian s q^2)
  have hi (j k : Fin 3) : Integrable (F j k) volume :=
    (centerLiftGaussian_covariance s hs j k).1.const_mul _
  have hpoint (q : Spatial.EuclideanSpace3) : ‖A q‖^2*centerLiftGaussian s q^2 =
      ∑ j : Fin 3, ∑ k : Fin 3, F j k q := by
    rw [spatial_linear_norm_sq_expansion]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [F]
    ring
  have hsum (j : Fin 3) : Integrable (fun q => ∑ k : Fin 3, F j k q) volume :=
    integrable_finsetSum _ (fun k _ => hi j k)
  have hInt : Integrable (fun q => ∑ j : Fin 3, ∑ k : Fin 3, F j k q) volume :=
    integrable_finsetSum _ (fun j _ => hsum j)
  refine ⟨hInt.congr (ae_of_all _ (fun q => (hpoint q).symm)),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, ∑ j : Fin 3, ∑ k : Fin 3, F j k q :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = ∑ j : Fin 3, ∫ q : Spatial.EuclideanSpace3, ∑ k : Fin 3, F j k q :=
      integral_finsetSum _ (fun j _ => hsum j)
    _ = ∑ j : Fin 3, ∑ k : Fin 3, ⟪A (momentumAxis j),A (momentumAxis k)⟫_ℝ*
        (if j=k then s/2 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun k _ => hi j k)]
      apply Finset.sum_congr rfl
      intro k _
      change (∫ q : Spatial.EuclideanSpace3,
        ⟪A (momentumAxis j),A (momentumAxis k)⟫_ℝ*(q j*q k*centerLiftGaussian s q^2)) = _
      rw [integral_const_mul,(centerLiftGaussian_covariance s hs j k).2]
    _ = _ := by
      rw [spatial_trace_adjoint_comp]
      simp [Finset.mul_sum,mul_comm]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centeredScore_gaussian_remainder_constant (M : ℝ) (hM : 0 ≤ M) :
    ∃ T : ℝ, 0 < T ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (s : ℝ), 0 < s → ν.real Set.univ ≤ M → centerScoreMap ν 0=0 →
      Integrable (fun q : Spatial.EuclideanSpace3 =>
        ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2*centerLiftGaussian s q^2) volume ∧
      |(∫ q : Spatial.EuclideanSpace3,
        ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2*centerLiftGaussian s q^2)-
        (s/2)*LinearMap.trace ℝ Spatial.EuclideanSpace3
          ((centerResponseOperator ν 0).adjoint.comp (centerResponseOperator ν 0)).toLinearMap| ≤
        T*((Real.sqrt s)^3+s^2) := by
  obtain ⟨C,hC,hbound⟩ := centeredScore_squared_remainder_constant M hM
  let T : ℝ := C*(Real.sqrt (45/8)+15/4+1)
  have hT : 0 < T := by dsimp only [T]; positivity
  refine ⟨T,hT,?_⟩
  intro ν hν s hs hmass hzero
  let := hν
  let A := centerResponseOperator ν 0
  let F : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3 := fun q =>
    centerScoreMap (translatedProbabilityMeasure q ν) 0
  have hF : Continuous F := by
    have hc : Continuous (centerScoreMap ν) := continuous_iff_continuousAt.mpr
      (fun q => (centerScoreMap_hasFDerivAt ν q).continuousAt)
    have he : F = fun q => centerScoreMap ν (-q) := funext (centerScoreMap_translate_origin ν)
    rw [he]
    exact hc.comp continuous_neg
  let D : Spatial.EuclideanSpace3 → ℝ := fun q =>
    (‖F q‖^2-‖A q‖^2)*centerLiftGaussian s q^2
  let H : Spatial.EuclideanSpace3 → ℝ := fun q =>
    C*(‖q‖^3*centerLiftGaussian s q^2+‖q‖^4*centerLiftGaussian s q^2)
  have hHI : Integrable H volume :=
    ((centerLiftGaussian_radial_third s hs).1.add (centerLiftGaussian_radial_fourth s hs).1).const_mul C
  have hpoint (q : Spatial.EuclideanSpace3) : ‖D q‖ ≤ H q := by
    change ‖(‖F q‖^2-‖A q‖^2)*centerLiftGaussian s q^2‖ ≤ H q
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (centerLiftGaussian s q))]
    have ht := mul_le_mul_of_nonneg_right (hbound ν q hmass hzero) (sq_nonneg (centerLiftGaussian s q))
    exact ht.trans_eq (by dsimp only [H]; ring)
  have hDI : Integrable D volume := by
    apply hHI.mono' _ (ae_of_all volume hpoint)
    exact (((hF.norm.pow 2).sub (A.continuous.norm.pow 2)).mul
      ((centerLiftGaussian_contDiff s).continuous.pow 2)).aestronglyMeasurable
  have hLin := centerLiftGaussian_linear_second_moment s hs A
  have hFI : Integrable (fun q : Spatial.EuclideanSpace3 => ‖F q‖^2*centerLiftGaussian s q^2) volume := by
    apply (hDI.add hLin.1).congr
    filter_upwards [] with q
    dsimp only [D,Pi.add_apply,Pi.sub_apply]
    ring
  refine ⟨hFI,?_⟩
  have hError : (∫ q : Spatial.EuclideanSpace3, ‖F q‖^2*centerLiftGaussian s q^2)-
      (s/2)*LinearMap.trace ℝ Spatial.EuclideanSpace3 (A.adjoint.comp A).toLinearMap = ∫ q, D q := by
    rw [← hLin.2,← integral_sub hFI hLin.1]
    apply integral_congr_ae
    filter_upwards [] with q
    dsimp only [D,Pi.add_apply,Pi.sub_apply]
    ring
  rw [hError]
  have hIntegral : |∫ q, D q| ≤ ∫ q, H q := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hHI (ae_of_all volume hpoint)
  have hHvalue : (∫ q, H q) = C*((∫ q : Spatial.EuclideanSpace3, ‖q‖^3*centerLiftGaussian s q^2)+15*s^2/4) := by
    dsimp only [H]
    rw [integral_const_mul,integral_add (centerLiftGaussian_radial_third s hs).1
      (centerLiftGaussian_radial_fourth s hs).1,(centerLiftGaussian_radial_fourth s hs).2]
  have hThird := (centerLiftGaussian_radial_third s hs).2
  have hAdd : (∫ q : Spatial.EuclideanSpace3, ‖q‖^3*centerLiftGaussian s q^2)+15*s^2/4 ≤
      Real.sqrt (45/8)*(Real.sqrt s)^3+15*s^2/4 := by linarith only [hThird]
  have hUpper := mul_le_mul_of_nonneg_left hAdd hC.le
  have h3 : C*Real.sqrt (45/8) ≤ T := by
    have hnon := Real.sqrt_nonneg (45/8)
    dsimp only [T]
    nlinarith only [hC,hnon]
  have h4 : C*(15/4) ≤ T := by
    have hnon := Real.sqrt_nonneg (45/8)
    dsimp only [T]
    nlinarith only [hC,mul_nonneg hC.le hnon]
  calc
    _ ≤ ∫ q, H q := hIntegral
    _ = C*((∫ q : Spatial.EuclideanSpace3, ‖q‖^3*centerLiftGaussian s q^2)+15*s^2/4) := hHvalue
    _ ≤ C*(Real.sqrt (45/8)*(Real.sqrt s)^3+15*s^2/4) := hUpper
    _ = (C*Real.sqrt (45/8))*(Real.sqrt s)^3+(C*(15/4))*s^2 := by ring
    _ ≤ T*(Real.sqrt s)^3+T*s^2 := add_le_add (mul_le_mul_of_nonneg_right h3 (by positivity))
      (mul_le_mul_of_nonneg_right h4 (sq_nonneg s))
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem centerLiftWidthSquared_factor (α : ℝ) :
    centerLiftWidthSquared α=(2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹*α⁻¹^2 := by
  unfold centerLiftWidthSquared
  rw [mul_inv_rev,inv_pow]
  ring

theorem centerLiftWidthSquared_sqrt (α : ℝ) (hα : 0 < α) :
    Real.sqrt (centerLiftWidthSquared α) = Real.sqrt ((2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹)*α⁻¹ := by
  have hG := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
  rw [centerLiftWidthSquared_factor,Real.sqrt_mul (by positivity : 0 ≤ (2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹),
    Real.sqrt_sq_eq_abs,abs_of_nonneg (inv_nonneg.mpr hα.le)]

theorem exists_centerLiftWidth_cubic_bound (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 1 ≤ α →
      T*((Real.sqrt (centerLiftWidthSquared α))^3+(centerLiftWidthSquared α)^2) ≤ C*α⁻¹^3 := by
  have hG := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
  let c : ℝ := (2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  let C : ℝ := T*((Real.sqrt c)^3+c^2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro α hα
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hi : α⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hαpos).mpr (by simpa only [one_mul] using hα)
  have hpow : α⁻¹^4 ≤ α⁻¹^3 := by
    calc
      _ = α⁻¹^3*α⁻¹ := by ring
      _ ≤ α⁻¹^3*1 := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := mul_one _
  have he : T*((Real.sqrt (centerLiftWidthSquared α))^3+(centerLiftWidthSquared α)^2) =
      T*((Real.sqrt c)^3*α⁻¹^3+c^2*α⁻¹^4) := by
    rw [centerLiftWidthSquared_sqrt α hαpos,centerLiftWidthSquared_factor]
    dsimp only [c]
    ring
  have hm := mul_le_mul_of_nonneg_left hpow (sq_nonneg c)
  have hsum : (Real.sqrt c)^3*α⁻¹^3+c^2*α⁻¹^4 ≤ (Real.sqrt c)^3*α⁻¹^3+c^2*α⁻¹^3 := by
    linarith only [hm]
  calc
    _ = T*((Real.sqrt c)^3*α⁻¹^3+c^2*α⁻¹^4) := he
    _ ≤ T*((Real.sqrt c)^3*α⁻¹^3+c^2*α⁻¹^3) := mul_le_mul_of_nonneg_left hsum hT.le
    _ = C*α⁻¹^3 := by dsimp only [C]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centeredScore_gaussian_alpha_error (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (α : ℝ), 1 ≤ α → ν.real Set.univ ≤ M → centerScoreMap ν 0=0 →
      Integrable (fun q : Spatial.EuclideanSpace3 =>
        ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2*centerLiftGaussianAlpha α q^2) volume ∧
      |(∫ q : Spatial.EuclideanSpace3,
        ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2*centerLiftGaussianAlpha α q^2)-
        (centerLiftWidthSquared α/2)*LinearMap.trace ℝ Spatial.EuclideanSpace3
          ((centerResponseOperator ν 0).adjoint.comp (centerResponseOperator ν 0)).toLinearMap| ≤ C*α⁻¹^3 := by
  obtain ⟨T,hT,hGaussian⟩ := centeredScore_gaussian_remainder_constant M hM
  obtain ⟨C,hC,hWidth⟩ := exists_centerLiftWidth_cubic_bound T hT
  refine ⟨C,hC,?_⟩
  intro ν hν α hα hmass hzero
  let := hν
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have h := hGaussian ν (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hαpos) hmass hzero
  exact ⟨h.1,h.2.trans (hWidth α hα)⟩

end Spatial.Analysis

end
end
