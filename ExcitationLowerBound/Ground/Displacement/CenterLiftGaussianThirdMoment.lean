import ExcitationLowerBound.Center.Measure.CenterLiftSector
import ExcitationLowerBound.Ground.Displacement.RealGaussianMomentRatios
import StrongCoupling.Analysis.Riesz.HeatKernel
import StrongCoupling.Spatial.Basic

/-!
# Center Lift Gaussian Third Moment
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem realGaussian_nat_moment_integrable (b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x^n*Real.exp (-b*x^2)) := by
  have hq : (-1:ℝ) < (n:ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hq

theorem centerLiftGaussian_sq_toLp (s : ℝ) (hs : 0 < s) (v : Fin 3 → ℝ) :
    centerLiftGaussian s (WithLp.toLp 2 v)^2 =
      (Real.pi*s)^(-(3:ℝ)/2)*∏ i : Fin 3, Real.exp (-(v i)^2/s) := by
  rw [centerLiftGaussian_sq s hs]
  unfold StrongCoupling.Analysis.Riesz.heatKernel
  have hbase : 4*Real.pi*(s/4)=Real.pi*s := by ring
  have hden : 4*(s/4)=s := by ring
  rw [hbase,hden]
  have hn : ‖(WithLp.toLp 2 v : Spatial.EuclideanSpace3)‖^2 = ∑ i : Fin 3, (v i)^2 :=
    EuclideanSpace.real_norm_sq_eq _
  have he : -(∑ i : Fin 3, (v i)^2)/s = ∑ i : Fin 3, (-(v i)^2/s) := by
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
  rw [hn,he,Real.exp_sum]

theorem centerLiftGaussian_monomial_toLp (s : ℝ) (hs : 0 < s) (m : Fin 3 → ℕ) (v : Fin 3 → ℝ) :
    (∏ i : Fin 3, (v i)^(m i))*centerLiftGaussian s (WithLp.toLp 2 v)^2 =
      (Real.pi*s)^(-(3:ℝ)/2)*∏ i : Fin 3, ((v i)^(m i)*Real.exp (-(v i)^2/s)) := by
  rw [centerLiftGaussian_sq_toLp s hs,Finset.prod_mul_distrib]
  ring

theorem centerLiftGaussian_monomial_integrable (s : ℝ) (hs : 0 < s) (m : Fin 3 → ℕ) :
    Integrable (fun q : Spatial.EuclideanSpace3 => (∏ i : Fin 3, (q i)^(m i))*centerLiftGaussian s q^2) volume := by
  apply ((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding).mp
  have hi : Integrable (fun v : Fin 3 → ℝ =>
      (Real.pi*s)^(-(3:ℝ)/2)*∏ i : Fin 3, ((v i)^(m i)*Real.exp (-(v i)^2/s))) volume := by
    have hline (i : Fin 3) : Integrable (fun x : ℝ => x^(m i)*Real.exp (-x^2/s)) volume := by
      have h := realGaussian_nat_moment_integrable s⁻¹ (inv_pos.mpr hs) (m i)
      have he : (fun x : ℝ => x^(m i)*Real.exp (-(s⁻¹)*x^2)) =
          (fun x : ℝ => x^(m i)*Real.exp (-x^2/s)) := by
        funext x
        congr 1
        congr 1
        ring
      rw [he] at h
      exact h
    have hprod : Integrable (fun v : Fin 3 → ℝ =>
        ∏ i : Fin 3, ((v i)^(m i)*Real.exp (-(v i)^2/s))) volume :=
      Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
        (f := fun (i : Fin 3) (x : ℝ) => x^(m i)*Real.exp (-x^2/s)) hline
    exact hprod.const_mul _
  apply hi.congr
  exact ae_of_all _ (fun v => (centerLiftGaussian_monomial_toLp s hs m v).symm)

theorem centerLiftGaussian_monomial_integral (s : ℝ) (hs : 0 < s) (m : Fin 3 → ℕ) :
    (∫ q : Spatial.EuclideanSpace3, (∏ i : Fin 3, (q i)^(m i))*centerLiftGaussian s q^2) =
      (Real.pi*s)^(-(3:ℝ)/2)*∏ i : Fin 3, ∫ x : ℝ, x^(m i)*Real.exp (-x^2/s) := by
  have h := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding
    (fun q : Spatial.EuclideanSpace3 => (∏ i : Fin 3, (q i)^(m i))*centerLiftGaussian s q^2)
  calc
    _ = ∫ v : Fin 3 → ℝ, (∏ i : Fin 3, (v i)^(m i))*centerLiftGaussian s (WithLp.toLp 2 v)^2 := h.symm
    _ = ∫ v : Fin 3 → ℝ, (Real.pi*s)^(-(3:ℝ)/2)*
        ∏ i : Fin 3, ((v i)^(m i)*Real.exp (-(v i)^2/s)) :=
      integral_congr_ae (ae_of_all _ (centerLiftGaussian_monomial_toLp s hs m))
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun r : ℝ => (Real.pi*s)^(-(3:ℝ)/2)*r)
        (integral_fintype_prod_volume_eq_prod (fun (i : Fin 3) (x : ℝ) => x^(m i)*Real.exp (-x^2/s)))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem realGaussianWidth_even_moment_recurrence (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (∫ x : ℝ, x^(2*(n+1))*Real.exp (-x^2/s)) =
      ((((2*n:ℕ):ℝ)+1)*s/2)*(∫ x : ℝ, x^(2*n)*Real.exp (-x^2/s)) := by
  have h := realGaussian_even_moment_recurrence s⁻¹ (inv_pos.mpr hs) n
  have he (x : ℝ) : -(s⁻¹)*x^2 = -x^2/s := by ring
  simp_rw [he] at h
  have hc : ((((2*n:ℕ):ℝ)+1)/(2*s⁻¹)) = ((((2*n:ℕ):ℝ)+1)*s/2) := by
    field_simp [ne_of_gt hs]

  rw [hc] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

def centerGaussianEvenMonomial (s : ℝ) (h : Fin 3 → ℕ) (q : Spatial.EuclideanSpace3) : ℝ :=
  (∏ i : Fin 3, (q i)^(2*h i))*centerLiftGaussian s q^2

def centerGaussianEvenMoment (s : ℝ) (h : Fin 3 → ℕ) : ℝ := ∫ q, centerGaussianEvenMonomial s h q

theorem centerGaussianEvenMonomial_integrable (s : ℝ) (hs : 0 < s) (h : Fin 3 → ℕ) :
    Integrable (centerGaussianEvenMonomial s h) volume :=
  centerLiftGaussian_monomial_integrable s hs (fun i => 2*h i)

theorem centerGaussianEvenMoment_product (s : ℝ) (hs : 0 < s) (h : Fin 3 → ℕ) :
    centerGaussianEvenMoment s h = (Real.pi*s)^(-(3:ℝ)/2)*
      ∏ i : Fin 3, ∫ x : ℝ, x^(2*h i)*Real.exp (-x^2/s) :=
  centerLiftGaussian_monomial_integral s hs (fun i => 2*h i)

theorem centerGaussianEvenMoment_zero (s : ℝ) (hs : 0 < s) :
    centerGaussianEvenMoment s (fun _ => 0) = 1 := by
  simpa only [centerGaussianEvenMoment,centerGaussianEvenMonomial,mul_zero,pow_zero,
    Finset.prod_const_one,one_mul] using centerLiftGaussian_integral_sq s hs

theorem centerGaussianEvenMoment_succ (s : ℝ) (hs : 0 < s) (h : Fin 3 → ℕ) (j : Fin 3) :
    centerGaussianEvenMoment s (Function.update h j (h j+1)) =
      ((((2*h j:ℕ):ℝ)+1)*s/2)*centerGaussianEvenMoment s h := by
  classical
  let I : ℕ → ℝ := fun n => ∫ x : ℝ, x^(2*n)*Real.exp (-x^2/s)
  have he : (fun k : Fin 3 => I (Function.update h j (h j+1) k)) =
      Function.update (fun k => I (h k)) j (I (h j+1)) := by
    funext k
    by_cases hk : k=j
    · subst k
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
  rw [centerGaussianEvenMoment_product s hs,centerGaussianEvenMoment_product s hs]
  change (Real.pi*s)^(-(3:ℝ)/2)*(∏ k : Fin 3, I (Function.update h j (h j+1) k)) =
    ((((2*h j:ℕ):ℝ)+1)*s/2)*((Real.pi*s)^(-(3:ℝ)/2)*(∏ k : Fin 3, I (h k)))
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ j)]
  have hp : (∏ k : Fin 3, I (h k)) = I (h j)*(∏ k ∈ Finset.univ.erase j, I (h k)) :=
    (Finset.mul_prod_erase Finset.univ (fun k => I (h k)) (Finset.mem_univ j)).symm
  rw [hp]
  have hi : I (h j+1) = ((((2*h j:ℕ):ℝ)+1)*s/2)*I (h j) :=
    realGaussianWidth_even_moment_recurrence s hs (h j)
  rw [hi]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

def centerGaussianEvenDegree (h : Fin 3 → ℕ) : ℝ := ∑ j : Fin 3, (((2*h j:ℕ):ℝ)+1)

theorem centerGaussianEvenDegree_shift (h : Fin 3 → ℕ) (j : Fin 3) :
    centerGaussianEvenDegree (Function.update h j (h j+1)) = centerGaussianEvenDegree h+2 := by
  classical
  have he : (fun k : Fin 3 => (((2*Function.update h j (h j+1) k:ℕ):ℝ)+1)) =
      Function.update (fun k => (((2*h k:ℕ):ℝ)+1)) j ((((2*h j:ℕ):ℝ)+3)) := by
    funext k
    by_cases hk : k=j
    · subst k
      simp only [Function.update_self,Nat.mul_add,Nat.mul_one,Nat.cast_add,Nat.cast_ofNat]
      ring
    · simp only [Function.update_of_ne hk]
  unfold centerGaussianEvenDegree
  rw [he,Finset.sum_update_of_mem (Finset.mem_univ j)]
  rw [show (∑ k : Fin 3, (((2*h k:ℕ):ℝ)+1)) =
      ((((2*h j:ℕ):ℝ)+1)) + ∑ k ∈ Finset.univ.erase j, (((2*h k:ℕ):ℝ)+1) from
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

theorem centerGaussianEvenMonomial_shift (s : ℝ) (h : Fin 3 → ℕ) (j : Fin 3) (q : Spatial.EuclideanSpace3) :
    (q j)^2*centerGaussianEvenMonomial s h q =
      centerGaussianEvenMonomial s (Function.update h j (h j+1)) q := by
  classical
  have he : (fun k : Fin 3 => (q k)^(2*Function.update h j (h j+1) k)) =
      Function.update (fun k => (q k)^(2*h k)) j ((q j)^(2*(h j+1))) := by
    funext k
    by_cases hk : k=j
    · subst k; simp only [Function.update_self]
    · simp only [Function.update_of_ne hk]
  unfold centerGaussianEvenMonomial
  rw [he,Finset.prod_update_of_mem (Finset.mem_univ j)]
  have hp : (∏ k : Fin 3, (q k)^(2*h k)) =
      (q j)^(2*h j)*(∏ k ∈ Finset.univ.erase j, (q k)^(2*h k)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  rw [hp,show 2*(h j+1)=2*h j+2 by omega,pow_add]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

def centerGaussianRadialEvenWeight (s : ℝ) (m : ℕ) (h : Fin 3 → ℕ) (q : Spatial.EuclideanSpace3) : ℝ :=
  (∑ j : Fin 3, (q j)^2)^m * centerGaussianEvenMonomial s h q

theorem centerGaussianRadialEvenWeight_succ (s : ℝ) (m : ℕ) (h : Fin 3 → ℕ) (q : Spatial.EuclideanSpace3) :
    centerGaussianRadialEvenWeight s (m+1) h q =
      ∑ j : Fin 3, centerGaussianRadialEvenWeight s m (Function.update h j (h j+1)) q := by
  unfold centerGaussianRadialEvenWeight
  rw [pow_succ,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [centerGaussianEvenMonomial_shift]

theorem centerGaussianRadialEvenWeight_moments (s : ℝ) (hs : 0 < s) (m : ℕ) (h : Fin 3 → ℕ) :
    Integrable (centerGaussianRadialEvenWeight s m h) volume ∧
      (∫ q, centerGaussianRadialEvenWeight s m h q) =
        centerGaussianEvenMoment s h*(s/2)^m*
          ∏ l ∈ Finset.range m, (centerGaussianEvenDegree h+2*(l:ℝ)) := by
  classical
  induction m generalizing h with
  | zero =>
    have he : centerGaussianRadialEvenWeight s 0 h = centerGaussianEvenMonomial s h := by
      funext q
      simp only [centerGaussianRadialEvenWeight,pow_zero,one_mul]
    rw [he]
    exact ⟨centerGaussianEvenMonomial_integrable s hs h,by simp only [pow_zero,mul_one,
      Finset.range_zero,Finset.prod_empty,centerGaussianEvenMoment]⟩
  | succ m ih =>
    have he : centerGaussianRadialEvenWeight s (m+1) h =
        fun q => ∑ j : Fin 3, centerGaussianRadialEvenWeight s m (Function.update h j (h j+1)) q :=
      funext (centerGaussianRadialEvenWeight_succ s m h)
    have hi (j : Fin 3) := (ih (Function.update h j (h j+1))).1
    rw [he]
    refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp_rw [(ih _).2,centerGaussianEvenDegree_shift,centerGaussianEvenMoment_succ s hs]
    have hsum : (∑ j : Fin 3, ((((2*h j:ℕ):ℝ)+1)*s/2)*centerGaussianEvenMoment s h*(s/2)^m*
        ∏ l ∈ Finset.range m, (centerGaussianEvenDegree h+2+2*(l:ℝ))) =
        (∑ j : Fin 3, (((2*h j:ℕ):ℝ)+1))*(s/2)*centerGaussianEvenMoment s h*(s/2)^m*
          ∏ l ∈ Finset.range m, (centerGaussianEvenDegree h+2+2*(l:ℝ)) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    change centerGaussianEvenDegree h*(s/2)*centerGaussianEvenMoment s h*(s/2)^m*
      (∏ l ∈ Finset.range m, (centerGaussianEvenDegree h+2+2*(l:ℝ))) = _
    rw [Finset.prod_range_succ']
    have hp : (∏ l ∈ Finset.range m, (centerGaussianEvenDegree h+2+2*(l:ℝ))) =
        ∏ l ∈ Finset.range m, (centerGaussianEvenDegree h+2*((l+1:ℕ):ℝ)) := by
      apply Finset.prod_congr rfl
      intro l _
      push_cast
      ring
    rw [hp,pow_succ]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem centerGaussianEvenDegree_zero : centerGaussianEvenDegree (fun _ => 0)=3 := by
  norm_num [centerGaussianEvenDegree]

theorem centerGaussianRadialEvenWeight_zeroIndex (s : ℝ) (m : ℕ) (q : Spatial.EuclideanSpace3) :
    centerGaussianRadialEvenWeight s m (fun _ => 0) q = ‖q‖^(2*m)*centerLiftGaussian s q^2 := by
  simp only [centerGaussianRadialEvenWeight,centerGaussianEvenMonomial,mul_zero,pow_zero,
    Finset.prod_const_one,one_mul]
  rw [← EuclideanSpace.real_norm_sq_eq,← pow_mul]

theorem centerLiftGaussian_radial_even_moments (s : ℝ) (hs : 0 < s) (m : ℕ) :
    Integrable (fun q : Spatial.EuclideanSpace3 => ‖q‖^(2*m)*centerLiftGaussian s q^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖q‖^(2*m)*centerLiftGaussian s q^2) =
        (s/2)^m*∏ l ∈ Finset.range m, (3+2*(l:ℝ)) := by
  have hm := centerGaussianRadialEvenWeight_moments s hs m (fun _ => 0)
  refine ⟨hm.1.congr (ae_of_all _ (centerGaussianRadialEvenWeight_zeroIndex s m)),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, centerGaussianRadialEvenWeight s m (fun _ => 0) q :=
      integral_congr_ae (ae_of_all _ (fun q => (centerGaussianRadialEvenWeight_zeroIndex s m q).symm))
    _ = _ := by
      rw [hm.2,centerGaussianEvenMoment_zero s hs,centerGaussianEvenDegree_zero,one_mul]

theorem centerLiftGaussian_radial_second (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : Spatial.EuclideanSpace3 => ‖q‖^2*centerLiftGaussian s q^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖q‖^2*centerLiftGaussian s q^2)=3*s/2 := by
  have hm := centerLiftGaussian_radial_even_moments s hs 1
  norm_num [Finset.prod_range_succ] at hm
  exact ⟨hm.1,hm.2.trans (by ring)⟩

theorem centerLiftGaussian_radial_fourth (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : Spatial.EuclideanSpace3 => ‖q‖^4*centerLiftGaussian s q^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖q‖^4*centerLiftGaussian s q^2)=15*s^2/4 := by
  have hm := centerLiftGaussian_radial_even_moments s hs 2
  norm_num [Finset.prod_range_succ] at hm
  exact ⟨hm.1,hm.2.trans (by ring)⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerLiftGaussian_radial_third (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : Spatial.EuclideanSpace3 => ‖q‖^3*centerLiftGaussian s q^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖q‖^3*centerLiftGaussian s q^2) ≤
        Real.sqrt (45/8)*(Real.sqrt s)^3 := by
  let f : Spatial.EuclideanSpace3 → ℝ := fun q => ‖q‖*centerLiftGaussian s q
  let g : Spatial.EuclideanSpace3 → ℝ := fun q => ‖q‖^2*centerLiftGaussian s q
  have hfSq : (fun q => f q^2)=(fun q => ‖q‖^2*centerLiftGaussian s q^2) := by
    funext q
    dsimp only [f]
    ring
  have hgSq : (fun q => g q^2)=(fun q => ‖q‖^4*centerLiftGaussian s q^2) := by
    funext q
    dsimp only [g]
    ring
  have hf : MemLp f 2 volume := by
    apply (memLp_two_iff_integrable_sq
      ((continuous_norm.mul (centerLiftGaussian_contDiff s).continuous).aestronglyMeasurable)).mpr
    change Integrable (fun q => f q^2) volume
    rw [hfSq]
    exact (centerLiftGaussian_radial_second s hs).1
  have hg : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq
      (((continuous_norm.pow 2).mul (centerLiftGaussian_contDiff s).continuous).aestronglyMeasurable)).mpr
    change Integrable (fun q => g q^2) volume
    rw [hgSq]
    exact (centerLiftGaussian_radial_fourth s hs).1
  have hfg : (fun q => f q*g q)=(fun q => ‖q‖^3*centerLiftGaussian s q^2) := by
    funext q
    dsimp only [f,g]
    ring
  have hi : Integrable (fun q => f q*g q) volume := hf.integrable_mul hg
  refine ⟨hfg ▸ hi,?_⟩
  have hf' : MemLp f (ENNReal.ofReal (2:ℝ)) volume := by simpa only [ENNReal.ofReal_ofNat] using hf
  have hg' : MemLp g (ENNReal.ofReal (2:ℝ)) volume := by simpa only [ENNReal.ofReal_ofNat] using hg
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all volume (fun q => mul_nonneg (norm_nonneg q) (centerLiftGaussian_pos s hs q).le))
    (ae_of_all volume (fun q => mul_nonneg (sq_nonneg ‖q‖) (centerLiftGaussian_pos s hs q).le)) hf' hg'
  simp only [Real.rpow_two] at hCS
  rw [hfg,hfSq,hgSq,(centerLiftGaussian_radial_second s hs).2,
    (centerLiftGaussian_radial_fourth s hs).2,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hCS
  have hroot : ((Real.sqrt s)^3)^2=s^3 := by
    calc
      _ = ((Real.sqrt s)^2)^3 := by ring
      _ = s^3 := by rw [Real.sq_sqrt hs.le]
  have hcalc : Real.sqrt (3*s/2)*Real.sqrt (15*s^2/4) =
      Real.sqrt (45/8)*(Real.sqrt s)^3 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 3*s/2)]
    have he : (3*s/2)*(15*s^2/4)=(45/8)*s^3 := by ring
    rw [he,← hroot,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 45/8),Real.sqrt_sq_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg s) 3)]
  exact hCS.trans_eq hcalc

end Spatial.Analysis

end
end
