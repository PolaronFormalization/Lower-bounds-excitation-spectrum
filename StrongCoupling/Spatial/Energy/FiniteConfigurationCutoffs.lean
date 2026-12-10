import StrongCoupling.Analysis.Sobolev.Scale
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationCutoffs
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields

/-!
# Finite Configuration Cutoffs
-/

section

/-! The exact total-direction cutoff calculus used in the common graph
product rule. No individual particle derivative of the input is assumed. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff Classical
namespace Spatial.Bosons

def configurationCutoffTotalDerivative (n : ℕ) (R : ℝ) (j : Fin 3) (Y : Coordinates n) : ℝ :=
  fderiv ℝ (configurationCutoff n R) Y (fun _ => Spatial.Analysis.momentumAxis j)

theorem configurationCutoffTotalDerivative_continuous (n : ℕ) (R : ℝ) (j : Fin 3) :
    Continuous (configurationCutoffTotalDerivative n R j) :=
  ((configurationCutoff_contDiff n R).continuous_fderiv (by simp : (∞ : ℕ∞ω) ≠ 0)).clm_apply continuous_const

theorem configurationCutoff_path_hasDerivAt (n : ℕ) (R : ℝ) (j : Fin 3)
    (Y : Coordinates n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => configurationCutoff n R
        (Y+s • (fun _ => Spatial.Analysis.momentumAxis j)))
      (configurationCutoffTotalDerivative n R j (Y+t • (fun _ => Spatial.Analysis.momentumAxis j))) t := by
  have hf : HasFDerivAt (configurationCutoff n R)
      (fderiv ℝ (configurationCutoff n R) (Y+t • (fun _ => Spatial.Analysis.momentumAxis j)))
      (Y+t • (fun _ => Spatial.Analysis.momentumAxis j)) :=
    ((configurationCutoff_contDiff n R).differentiable (by simp)).differentiableAt.hasFDerivAt
  let L : ℝ →L[ℝ] Coordinates n := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (fun _ : Fin n => Spatial.Analysis.momentumAxis j)
  have h := (hf.comp t (L.hasFDerivAt.const_add Y)).hasDerivAt
  simpa only [L,Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,one_smul,configurationCutoffTotalDerivative] using h

/-- The total derivative inherits the actual permutation symmetry. -/
theorem configurationCutoffTotalDerivative_permutation (n : ℕ) (R : ℝ) (j : Fin 3)
    (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    configurationCutoffTotalDerivative n R j (fun i => Y (τ i)) = configurationCutoffTotalDerivative n R j Y := by
  have he : (fun t : ℝ => configurationCutoff n R
        ((fun i => Y (τ i))+t • (fun _ => Spatial.Analysis.momentumAxis j))) =
      (fun t : ℝ => configurationCutoff n R (Y+t • (fun _ => Spatial.Analysis.momentumAxis j))) := by
    funext t
    have harg : (fun i => Y (τ i))+t • (fun _ : Fin n => Spatial.Analysis.momentumAxis j) =
        (fun i => (Y+t • (fun _ : Fin n => Spatial.Analysis.momentumAxis j)) (τ i)) := by
      funext i
      rfl
    rw [harg]
    exact configurationCutoff_permutation n R τ (Y+t • (fun _ => Spatial.Analysis.momentumAxis j))
  have h₁ := configurationCutoff_path_hasDerivAt n R j (fun i => Y (τ i)) 0
  have h₂ := configurationCutoff_path_hasDerivAt n R j Y 0
  simp only [zero_smul,add_zero] at h₁ h₂
  rw [he] at h₁
  exact h₁.unique h₂

theorem configurationCutoff_negative_path_hasDerivAt (n : ℕ) (R : ℝ) (j : Fin 3)
    (Y : Coordinates n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => configurationCutoff n R
        (Y-s • (fun _ => Spatial.Analysis.momentumAxis j)))
      (-configurationCutoffTotalDerivative n R j (Y-t • (fun _ => Spatial.Analysis.momentumAxis j))) t := by
  have h := (configurationCutoff_path_hasDerivAt n R j Y (-t)).comp t (hasDerivAt_id t).neg
  simpa only [Function.comp_def,sub_eq_add_neg,neg_smul,mul_neg,mul_one] using h

def configurationCutoffDifferenceQuotient (n : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ) (Y : Coordinates n) : ℂ :=
  (t : ℂ)⁻¹ * ((configurationCutoff n R (Y-t • (fun _ => Spatial.Analysis.momentumAxis j)) : ℂ) -
    (configurationCutoff n R Y : ℂ))

/-- Exact scalar limit for the multiplier part of the translation product rule. -/
theorem configurationCutoffDifferenceQuotient_tendsto (n : ℕ) (R : ℝ) (j : Fin 3) (Y : Coordinates n) :
    Tendsto (fun t : ℝ => configurationCutoffDifferenceQuotient n R j t Y) (𝓝[≠] 0)
      (𝓝 (-(configurationCutoffTotalDerivative n R j Y : ℂ))) := by
  have h := (configurationCutoff_negative_path_hasDerivAt n R j Y 0).ofReal_comp
  simp only [zero_smul,sub_zero,Complex.ofReal_neg] at h
  have he (t : ℝ) : t⁻¹ • ((configurationCutoff n R
      (Y-t • (fun _ => Spatial.Analysis.momentumAxis j)) : ℂ) - (configurationCutoff n R Y : ℂ)) =
      configurationCutoffDifferenceQuotient n R j t Y := by
    rw [RCLike.real_smul_eq_coe_mul]
    change ((t⁻¹ : ℝ) : ℂ) * _ = (t : ℂ)⁻¹ * _
    rw [Complex.ofReal_inv]
  simpa only [zero_add,zero_smul,sub_zero,he] using h.tendsto_slope_zero

/-- The exact uniform scalar quotient bound. Constants depend only on the
fixed sector and original cutoff, before the scale and translation parameter. -/
theorem configurationCutoffDifferenceQuotient_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ j : Fin 3, ∀ t : ℝ, ∀ Y : Coordinates n,
      ‖configurationCutoffDifferenceQuotient n R j t Y‖ ≤ C * R⁻¹ := by
  obtain ⟨C,hC,hb⟩ := configurationCutoff_totalDerivative_bound n
  refine ⟨C,hC,?_⟩
  intro R hR j t Y
  by_cases ht : t = 0
  · subst t
    simp only [configurationCutoffDifferenceQuotient,Complex.ofReal_zero,inv_zero,zero_mul,norm_zero]
    exact mul_nonneg hC (inv_nonneg.mpr hR.le)
  have hdiff : ‖configurationCutoff n R (Y-t • (fun _ => Spatial.Analysis.momentumAxis j)) -
      configurationCutoff n R Y‖ ≤ (C*R⁻¹)*|t| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (𝕜 := ℝ) (s := Set.univ) (x := (0 : ℝ)) (y := t)
      (fun s _ => (configurationCutoff_negative_path_hasDerivAt n R j Y s).hasDerivWithinAt)
      (fun s _ => by
        simpa only [norm_neg,configurationCutoffTotalDerivative] using
          hb R hR (Y-s • (fun _ => Spatial.Analysis.momentumAxis j)) j)
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
    simpa only [zero_smul,sub_zero,Real.norm_eq_abs] using h
  calc
    _ = |t|⁻¹ * ‖configurationCutoff n R (Y-t • (fun _ => Spatial.Analysis.momentumAxis j)) -
        configurationCutoff n R Y‖ := by
      simp only [configurationCutoffDifferenceQuotient,← Complex.ofReal_sub,norm_mul,norm_inv,
        Complex.norm_real,Real.norm_eq_abs]
    _ ≤ |t|⁻¹ * ((C*R⁻¹)*|t|) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (abs_nonneg t))
    _ = C*R⁻¹ := by
      rw [mul_comm (C*R⁻¹) |t|,← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr ht),one_mul]

end Spatial.Bosons

end
end

section

/-! Strong limits of bounded configuration multipliers. This is the concrete
DCT interface for the cutoff translation product rule on the original Fock
space; no topological carrier of multiplier profiles is introduced. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

private theorem boundedMultiplier_filter_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter ℝ} [l.IsCountablyGenerated]
    (m : ℝ → X → ℂ) (m₀ : X → ℂ) (hm : ∀ t, Measurable (m t)) (hm₀ : Measurable m₀)
    {B : ℝ} (hb : ∀ t, ∀ᵐ x ∂μ, ‖m t x‖ ≤ B) (hb₀ : ∀ᵐ x ∂μ, ‖m₀ x‖ ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun t => m t x) l (𝓝 (m₀ x))) (u : Lp ℂ 2 μ) :
    Tendsto (fun t => Spatial.Analysis.boundedMultiplier (m t) (hm t) (hb t) u) l
      (𝓝 (Spatial.Analysis.boundedMultiplier m₀ hm₀ hb₀ u)) := by
  let z (t : ℝ) := Spatial.Analysis.boundedMultiplier (m t) (hm t) (hb t) u
  let v := Spatial.Analysis.boundedMultiplier m₀ hm₀ hb₀ u
  let F (t : ℝ) (x : X) : ℝ := ‖(m t x-m₀ x) • u x‖ ^ 2
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (((hm t).sub hm₀).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)).norm.pow 2
  have hbound (t : ℝ) : ∀ᵐ x ∂μ, ‖F t x‖ ≤ 4*B^2*‖u x‖^2 := by
    filter_upwards [hb t,hb₀] with x hx hx₀
    have hc := (norm_sub_le (m t x) (m₀ x)).trans (add_le_add hx hx₀)
    have hp := pow_le_pow_left₀ (norm_nonneg (m t x-m₀ x)) hc 2
    have hs : ‖m t x-m₀ x‖^2 ≤ 4*B^2 := by nlinarith
    change ‖‖(m t x-m₀ x) • u x‖ ^ 2‖ ≤ 4*B^2*‖u x‖^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖(m t x-m₀ x) • u x‖)),norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg (‖u x‖))
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) l (𝓝 (0 : ℝ)) := by
    filter_upwards [ht] with x hx
    simpa only [F,sub_self,zero_smul,norm_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true] using
      (((hx.sub_const (m₀ x)).smul_const (u x)).norm.pow 2)
  have hi := ((Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)).const_mul (4*B^2)
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun x => 4*B^2*‖u x‖^2)
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hi hpoint
  have hnorm (t : ℝ) : ‖z t-v‖^2 = ∫ x, F t x ∂μ := by
    rw [Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (z t) v,
      Spatial.Analysis.boundedMultiplier_ae (m t) (hm t) (hb t) u,
      Spatial.Analysis.boundedMultiplier_ae m₀ hm₀ hb₀ u] with x hs hz hv
    simp only [Pi.sub_apply] at hs
    change ‖(z t-v : Lp ℂ 2 μ) x‖^2 = ‖(m t x-m₀ x) • u x‖^2
    rw [hs,← hz,← hv,sub_smul]
  have hsq : Tendsto (fun t => ‖z t-v‖^2) l (𝓝 (0 : ℝ)) := by
    simpa only [hnorm,integral_zero] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hroot

/-- Dominated coefficient limits give strong convergence of the actual
bounded symmetric multipliers on the original full Fock space. -/
theorem fockSpatialMultiplier_tendsto {l : Filter ℝ} [l.IsCountablyGenerated]
    (m : ℝ → ∀ n, Coordinates n → ℂ) (m₀ : ∀ n, Coordinates n → ℂ)
    (hm : ∀ t n, Measurable (m t n)) (hm₀ : ∀ n, Measurable (m₀ n))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t n Y, ‖m t n Y‖ ≤ B) (hb₀ : ∀ n Y, ‖m₀ n Y‖ ≤ B)
    (hp : ∀ t n (τ : Equiv.Perm (Fin n)) Y, m t n (fun i => Y (τ i)) = m t n Y)
    (hp₀ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₀ n (fun i => Y (τ i)) = m₀ n Y)
    (ht : ∀ n, ∀ᵐ Y ∂sectorMeasure n, Tendsto (fun t => m t n Y) l (𝓝 (m₀ n Y)))
    (u : BosonicFockSpace) :
    Tendsto (fun t => fockSpatialMultiplier (m t) (hm t) hB (hb t) (hp t) u) l
      (𝓝 (fockSpatialMultiplier m₀ hm₀ hB hb₀ hp₀ u)) := by
  let z (t : ℝ) := fockSpatialMultiplier (m t) (hm t) hB (hb t) (hp t) u
  let v := fockSpatialMultiplier m₀ hm₀ hB hb₀ hp₀ u
  have hclass (a : ∀ n, Coordinates n → ℂ) (ha : ∀ n, Measurable (a n))
      (hab : ∀ n Y, ‖a n Y‖ ≤ B)
      (hap : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i)) = a n Y) (n : ℕ) :
      SpatialInteraction.physicalSector n (fockSpatialMultiplier a ha hB hab hap u n) =
      Spatial.Analysis.boundedMultiplier (a n) (ha n) (Eventually.of_forall (hab n))
        (SpatialInteraction.physicalSector n (u n)) := by
    apply Lp.ext
    exact (fockSpatialMultiplier_ae a ha hB hab hap u n).symm.trans
      (Spatial.Analysis.boundedMultiplier_ae (a n) (ha n) (Eventually.of_forall (hab n)) _)
  have hsector (n : ℕ) : Tendsto (fun t => z t n) l (𝓝 (v n)) := by
    apply (SpatialInteraction.physicalSector n).isometry.tendsto_nhds_iff.mpr
    have h := boundedMultiplier_filter_tendsto (μ := sectorMeasure n) (l := l)
      (fun t => m t n) (m₀ n) (fun t => hm t n) (hm₀ n)
      (fun t => Eventually.of_forall (hb t n)) (Eventually.of_forall (hb₀ n)) (ht n)
      (SpatialInteraction.physicalSector n (u n))
    simpa only [Function.comp_def,z,v,hclass] using h
  let c (n : ℕ) := B*‖u n‖
  have hc : Summable (fun n => c n ^ 2) := by
    have h := ((Spatial.Analysis.memℓp_two_iff_sq _).mp u.property).mul_left (B^2)
    simpa only [c,mul_pow] using h
  have hcoord (a : ∀ n, Coordinates n → ℂ) (ha : ∀ n, Measurable (a n))
      (hab : ∀ n Y, ‖a n Y‖ ≤ B)
      (hap : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i)) = a n Y) (n : ℕ) :
      ‖fockSpatialMultiplier a ha hB hab hap u n‖ ≤ c n := by
    change ‖sectorSpatialMultiplier a ha hab hap n (u n)‖ ≤ B*‖u n‖
    exact ((sectorSpatialMultiplier a ha hab hap n).le_opNorm (u n)).trans
      (mul_le_mul_of_nonneg_right (sectorSpatialMultiplier_norm a ha hB hab hap n) (norm_nonneg _))
  have hd (t : ℝ) (n : ℕ) : ‖z t n-v n‖^2 ≤ 4*c n^2 := by
    have h := (norm_sub_le (z t n) (v n)).trans
      (add_le_add (hcoord (m t) (hm t) (hb t) (hp t) n) (hcoord m₀ hm₀ hb₀ hp₀ n))
    have hn := norm_nonneg (z t n-v n)
    nlinarith
  have hs : Tendsto (fun t => ∑' n, ‖z t n-v n‖^2) l (𝓝 (0 : ℝ)) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := l)
      (f := fun t n => ‖z t n-v n‖^2) (g := fun _ => (0 : ℝ)) (hc.mul_left 4)
      (fun n => by
        have hconst : Tendsto (fun _ : ℝ => v n) l (𝓝 (v n)) := tendsto_const_nhds
        simpa only [sub_self,norm_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true] using
          ((hsector n).sub hconst).norm.pow 2)
      (Eventually.of_forall (fun t n => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖z t n-v n‖))] using hd t n))
    simpa only [tsum_zero] using h
  have hsq : Tendsto (fun t => ‖z t-v‖^2) l (𝓝 (0 : ℝ)) := by
    simpa only [Spatial.Analysis.lp_norm_sq,lp.coeFn_sub,Pi.sub_apply] using hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hroot

end Spatial.Bosons

end
end

section

/-! Explicit finite-sector cutoff profiles for the common graph product rule.
All derivative constants are fixed before the spatial scale or translation
parameter; the original unscaled number convention is retained. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

def configurationCutoffDerivativeConstant (n : ℕ) : ℝ :=
  Classical.choose (configurationCutoffDifferenceQuotient_bound n)

theorem configurationCutoffDerivativeConstant_nonneg (n : ℕ) :
    0 ≤ configurationCutoffDerivativeConstant n :=
  (Classical.choose_spec (configurationCutoffDifferenceQuotient_bound n)).1

theorem configurationCutoffDerivativeConstant_quotient (n : ℕ) (R : ℝ) (hR : 0 < R)
    (j : Fin 3) (t : ℝ) (Y : Coordinates n) :
    ‖configurationCutoffDifferenceQuotient n R j t Y‖ ≤ configurationCutoffDerivativeConstant n * R⁻¹ :=
  (Classical.choose_spec (configurationCutoffDifferenceQuotient_bound n)).2 R hR j t Y

/-- The same fixed quotient constant controls the derivative by its verified limit. -/
theorem configurationCutoffDerivativeConstant_derivative (n : ℕ) (R : ℝ) (hR : 0 < R)
    (j : Fin 3) (Y : Coordinates n) :
    ‖configurationCutoffTotalDerivative n R j Y‖ ≤ configurationCutoffDerivativeConstant n * R⁻¹ := by
  have h := le_of_tendsto (configurationCutoffDifferenceQuotient_tendsto n R j Y).norm
    (Eventually.of_forall (fun t => configurationCutoffDerivativeConstant_quotient n R hR j t Y))
  simpa only [norm_neg,Complex.norm_real] using h

def finiteCutoffDerivativeConstant (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (M+1), configurationCutoffDerivativeConstant n

theorem finiteCutoffDerivativeConstant_nonneg (M : ℕ) : 0 ≤ finiteCutoffDerivativeConstant M :=
  Finset.sum_nonneg (fun n _ => configurationCutoffDerivativeConstant_nonneg n)

theorem configurationCutoffDerivativeConstant_le (M n : ℕ) (hn : n ≤ M) :
    configurationCutoffDerivativeConstant n ≤ finiteCutoffDerivativeConstant M :=
  Finset.single_le_sum (fun k _ => configurationCutoffDerivativeConstant_nonneg k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

def finiteCutoffCoefficient (M : ℕ) (R : ℝ) (n : ℕ) (Y : Coordinates n) : ℂ :=
  if n ≤ M then configurationCutoffCoefficient R n Y else 0

theorem finiteCutoffCoefficient_measurable (M : ℕ) (R : ℝ) (n : ℕ) :
    Measurable (finiteCutoffCoefficient M R n) := by
  change Measurable (fun Y : Coordinates n => if n ≤ M then configurationCutoffCoefficient R n Y else 0)
  by_cases hn : n ≤ M
  · simpa only [finiteCutoffCoefficient,ite_eq_left hn] using configurationCutoffCoefficient_measurable R n
  · simpa only [finiteCutoffCoefficient,ite_eq_right hn] using
      (measurable_const : Measurable (fun _ : Coordinates n => (0 : ℂ)))

theorem finiteCutoffCoefficient_bound (M : ℕ) (R : ℝ) (n : ℕ) (Y : Coordinates n) :
    ‖finiteCutoffCoefficient M R n Y‖ ≤ 1 := by
  by_cases hn : n ≤ M
  · simpa only [finiteCutoffCoefficient,ite_eq_left hn] using configurationCutoffCoefficient_bound R n Y
  · simp only [finiteCutoffCoefficient,ite_eq_right hn,norm_zero,zero_le_one]

theorem finiteCutoffCoefficient_permutation (M : ℕ) (R : ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    finiteCutoffCoefficient M R n (fun i => Y (τ i)) = finiteCutoffCoefficient M R n Y := by
  by_cases hn : n ≤ M
  · simpa only [finiteCutoffCoefficient,ite_eq_left hn] using configurationCutoffCoefficient_permutation R n τ Y
  · simp only [finiteCutoffCoefficient,ite_eq_right hn]

def shiftedFiniteCutoffCoefficient (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ)
    (n : ℕ) (Y : Coordinates n) : ℂ :=
  finiteCutoffCoefficient M R n (Y-t • (fun _ => Spatial.Analysis.momentumAxis j))

theorem shiftedFiniteCutoffCoefficient_measurable (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ) (n : ℕ) :
    Measurable (shiftedFiniteCutoffCoefficient M R j t n) :=
  (finiteCutoffCoefficient_measurable M R n).comp (measurable_id.sub measurable_const)

theorem shiftedFiniteCutoffCoefficient_bound (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ)
    (n : ℕ) (Y : Coordinates n) : ‖shiftedFiniteCutoffCoefficient M R j t n Y‖ ≤ 1 :=
  finiteCutoffCoefficient_bound M R n _

theorem shiftedFiniteCutoffCoefficient_permutation (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    shiftedFiniteCutoffCoefficient M R j t n (fun i => Y (τ i)) = shiftedFiniteCutoffCoefficient M R j t n Y := by
  have he : (fun i => Y (τ i))-t • (fun _ : Fin n => Spatial.Analysis.momentumAxis j) =
      (fun i => (Y-t • (fun _ : Fin n => Spatial.Analysis.momentumAxis j)) (τ i)) := by
    funext i
    rfl
  unfold shiftedFiniteCutoffCoefficient
  rw [he]
  exact finiteCutoffCoefficient_permutation M R n τ _

def finiteCutoffDerivativeCoefficient (M : ℕ) (R : ℝ) (j : Fin 3) (n : ℕ) (Y : Coordinates n) : ℂ :=
  if n ≤ M then (configurationCutoffTotalDerivative n R j Y : ℂ) else 0

theorem finiteCutoffDerivativeCoefficient_measurable (M : ℕ) (R : ℝ) (j : Fin 3) (n : ℕ) :
    Measurable (finiteCutoffDerivativeCoefficient M R j n) := by
  change Measurable (fun Y : Coordinates n => if n ≤ M then (configurationCutoffTotalDerivative n R j Y : ℂ) else 0)
  by_cases hn : n ≤ M
  · simpa only [finiteCutoffDerivativeCoefficient,ite_eq_left hn] using
      (configurationCutoffTotalDerivative_continuous n R j).measurable.complex_ofReal
  · simpa only [finiteCutoffDerivativeCoefficient,ite_eq_right hn] using
      (measurable_const : Measurable (fun _ : Coordinates n => (0 : ℂ)))

theorem finiteCutoffDerivativeCoefficient_permutation (M : ℕ) (R : ℝ) (j : Fin 3)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    finiteCutoffDerivativeCoefficient M R j n (fun i => Y (τ i)) = finiteCutoffDerivativeCoefficient M R j n Y := by
  by_cases hn : n ≤ M
  · simp only [finiteCutoffDerivativeCoefficient,ite_eq_left hn,configurationCutoffTotalDerivative_permutation]
  · simp only [finiteCutoffDerivativeCoefficient,ite_eq_right hn]

theorem finiteCutoffDerivativeCoefficient_bound (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3)
    (n : ℕ) (Y : Coordinates n) :
    ‖finiteCutoffDerivativeCoefficient M R j n Y‖ ≤ finiteCutoffDerivativeConstant M * R⁻¹ := by
  by_cases hn : n ≤ M
  · calc
      _ = ‖configurationCutoffTotalDerivative n R j Y‖ := by
        simp only [finiteCutoffDerivativeCoefficient,ite_eq_left hn,Complex.norm_real]
      _ ≤ configurationCutoffDerivativeConstant n * R⁻¹ := configurationCutoffDerivativeConstant_derivative n R hR j Y
      _ ≤ _ := mul_le_mul_of_nonneg_right (configurationCutoffDerivativeConstant_le M n hn) (inv_nonneg.mpr hR.le)
  · simp only [finiteCutoffDerivativeCoefficient,ite_eq_right hn,norm_zero]
    exact mul_nonneg (finiteCutoffDerivativeConstant_nonneg M) (inv_nonneg.mpr hR.le)

def finiteCutoffQuotientCoefficient (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ) (n : ℕ) (Y : Coordinates n) : ℂ :=
  (t : ℂ)⁻¹ * (shiftedFiniteCutoffCoefficient M R j t n Y-finiteCutoffCoefficient M R n Y)

theorem finiteCutoffQuotientCoefficient_measurable (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ) (n : ℕ) :
    Measurable (finiteCutoffQuotientCoefficient M R j t n) :=
  measurable_const.mul ((shiftedFiniteCutoffCoefficient_measurable M R j t n).sub
    (finiteCutoffCoefficient_measurable M R n))

theorem finiteCutoffQuotientCoefficient_permutation (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    finiteCutoffQuotientCoefficient M R j t n (fun i => Y (τ i)) = finiteCutoffQuotientCoefficient M R j t n Y := by
  unfold finiteCutoffQuotientCoefficient
  rw [shiftedFiniteCutoffCoefficient_permutation,finiteCutoffCoefficient_permutation]

theorem finiteCutoffQuotientCoefficient_bound (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3) (t : ℝ)
    (n : ℕ) (Y : Coordinates n) :
    ‖finiteCutoffQuotientCoefficient M R j t n Y‖ ≤ finiteCutoffDerivativeConstant M * R⁻¹ := by
  by_cases hn : n ≤ M
  · calc
      _ = ‖configurationCutoffDifferenceQuotient n R j t Y‖ := by
        simp only [finiteCutoffQuotientCoefficient,shiftedFiniteCutoffCoefficient,finiteCutoffCoefficient,
          ite_eq_left hn,configurationCutoffDifferenceQuotient,configurationCutoffCoefficient]
      _ ≤ configurationCutoffDerivativeConstant n * R⁻¹ := configurationCutoffDerivativeConstant_quotient n R hR j t Y
      _ ≤ _ := mul_le_mul_of_nonneg_right (configurationCutoffDerivativeConstant_le M n hn) (inv_nonneg.mpr hR.le)
  · simp only [finiteCutoffQuotientCoefficient,shiftedFiniteCutoffCoefficient,finiteCutoffCoefficient,
      ite_eq_right hn,sub_self,mul_zero,norm_zero]
    exact mul_nonneg (finiteCutoffDerivativeConstant_nonneg M) (inv_nonneg.mpr hR.le)

theorem finiteCutoffQuotientCoefficient_tendsto (M : ℕ) (R : ℝ) (j : Fin 3) (n : ℕ) (Y : Coordinates n) :
    Tendsto (fun t : ℝ => finiteCutoffQuotientCoefficient M R j t n Y) (𝓝[≠] 0)
      (𝓝 (-finiteCutoffDerivativeCoefficient M R j n Y)) := by
  by_cases hn : n ≤ M
  · simpa only [finiteCutoffQuotientCoefficient,shiftedFiniteCutoffCoefficient,finiteCutoffCoefficient,
      finiteCutoffDerivativeCoefficient,ite_eq_left hn,configurationCutoffDifferenceQuotient,
      configurationCutoffCoefficient] using configurationCutoffDifferenceQuotient_tendsto n R j Y
  · simpa only [finiteCutoffQuotientCoefficient,shiftedFiniteCutoffCoefficient,finiteCutoffCoefficient,
      finiteCutoffDerivativeCoefficient,ite_eq_right hn,sub_self,mul_zero,neg_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[≠] 0) (𝓝 0))

theorem finiteCutoffCoefficient_continuous (M : ℕ) (R : ℝ) (n : ℕ) :
    Continuous (finiteCutoffCoefficient M R n) := by
  change Continuous (fun Y : Coordinates n => if n ≤ M then configurationCutoffCoefficient R n Y else 0)
  by_cases hn : n ≤ M
  · simp only [ite_eq_left hn,configurationCutoffCoefficient]
    apply Complex.continuous_ofReal.comp
    change Continuous (fun Y : Coordinates n => ∏ i : Fin n, StrongCoupling.Analysis.Sobolev.spatialCutoff R (Y i))
    exact continuous_finsetProd _ (fun i _ =>
      (StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R).continuous.comp (continuous_apply i))
  · simpa only [ite_eq_right hn] using (continuous_const : Continuous (fun _ : Coordinates n => (0 : ℂ)))

def finiteConfigurationCutoffMap (M : ℕ) (R : ℝ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  fockSpatialMultiplier (finiteCutoffCoefficient M R) (finiteCutoffCoefficient_measurable M R)
    zero_le_one (finiteCutoffCoefficient_bound M R) (finiteCutoffCoefficient_permutation M R)

def shiftedFiniteConfigurationCutoffMap (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ) :
    BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  fockSpatialMultiplier (shiftedFiniteCutoffCoefficient M R j t)
    (shiftedFiniteCutoffCoefficient_measurable M R j t) zero_le_one
    (shiftedFiniteCutoffCoefficient_bound M R j t) (shiftedFiniteCutoffCoefficient_permutation M R j t)

/-- Translation differentiates chi(Y-t*e_j) to -D_j chi. This is the
actual bounded multiplier by that negative total derivative. -/
def finiteCutoffTranslationDerivativeMap (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3) :
    BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  fockSpatialMultiplier (fun n Y => -finiteCutoffDerivativeCoefficient M R j n Y)
    (fun n => (finiteCutoffDerivativeCoefficient_measurable M R j n).neg)
    (mul_nonneg (finiteCutoffDerivativeConstant_nonneg M) (inv_nonneg.mpr hR.le))
    (fun n Y => by simpa only [norm_neg] using finiteCutoffDerivativeCoefficient_bound M R hR j n Y)
    (fun n τ Y => congrArg Neg.neg (finiteCutoffDerivativeCoefficient_permutation M R j n τ Y))

def finiteCutoffQuotientMap (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3) (t : ℝ) :
    BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  fockSpatialMultiplier (finiteCutoffQuotientCoefficient M R j t)
    (finiteCutoffQuotientCoefficient_measurable M R j t)
    (mul_nonneg (finiteCutoffDerivativeConstant_nonneg M) (inv_nonneg.mpr hR.le))
    (finiteCutoffQuotientCoefficient_bound M R hR j t) (finiteCutoffQuotientCoefficient_permutation M R j t)

theorem finiteConfigurationCutoffMap_norm (M : ℕ) (R : ℝ) : ‖finiteConfigurationCutoffMap M R‖ ≤ 1 :=
  fockSpatialMultiplier_norm _ _ zero_le_one _ _

theorem shiftedFiniteConfigurationCutoffMap_norm (M : ℕ) (R : ℝ) (j : Fin 3) (t : ℝ) :
    ‖shiftedFiniteConfigurationCutoffMap M R j t‖ ≤ 1 :=
  fockSpatialMultiplier_norm _ _ zero_le_one _ _

theorem finiteCutoffTranslationDerivativeMap_norm (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3) :
    ‖finiteCutoffTranslationDerivativeMap M R hR j‖ ≤ finiteCutoffDerivativeConstant M*R⁻¹ :=
  fockSpatialMultiplier_norm _ _ _ _ _

theorem finiteCutoffQuotientMap_norm (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3) (t : ℝ) :
    ‖finiteCutoffQuotientMap M R hR j t‖ ≤ finiteCutoffDerivativeConstant M*R⁻¹ :=
  fockSpatialMultiplier_norm _ _ _ _ _

/-- Strong continuity of the translated multiplier, on every original Fock vector. -/
theorem shiftedFiniteConfigurationCutoffMap_tendsto (M : ℕ) (R : ℝ) (j : Fin 3) (u : BosonicFockSpace) :
    Tendsto (fun t : ℝ => shiftedFiniteConfigurationCutoffMap M R j t u) (𝓝[≠] 0)
      (𝓝 (finiteConfigurationCutoffMap M R u)) := by
  apply fockSpatialMultiplier_tendsto (fun t => shiftedFiniteCutoffCoefficient M R j t)
    (finiteCutoffCoefficient M R) (fun t => shiftedFiniteCutoffCoefficient_measurable M R j t)
    (finiteCutoffCoefficient_measurable M R) zero_le_one
    (fun t => shiftedFiniteCutoffCoefficient_bound M R j t) (finiteCutoffCoefficient_bound M R)
    (fun t => shiftedFiniteCutoffCoefficient_permutation M R j t) (finiteCutoffCoefficient_permutation M R)
  intro n
  apply Eventually.of_forall
  intro Y
  have hp : Continuous (fun t : ℝ => Y-t • (fun _ : Fin n => Spatial.Analysis.momentumAxis j)) := by
    apply continuous_pi
    intro i
    change Continuous (fun t : ℝ => Y i-t • Spatial.Analysis.momentumAxis j)
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have h := (((finiteCutoffCoefficient_continuous M R n).comp hp).tendsto 0).mono_left
    (show (𝓝[≠] (0 : ℝ)) ≤ 𝓝 0 from inf_le_left)
  simpa only [shiftedFiniteCutoffCoefficient,Function.comp_def,zero_smul,sub_zero] using h

/-- The multiplier quotients converge strongly to the genuine translation
coefficient derivative, with the same explicit finite-sector bound. -/
theorem finiteCutoffQuotientMap_tendsto (M : ℕ) (R : ℝ) (hR : 0 < R) (j : Fin 3) (u : BosonicFockSpace) :
    Tendsto (fun t : ℝ => finiteCutoffQuotientMap M R hR j t u) (𝓝[≠] 0)
      (𝓝 (finiteCutoffTranslationDerivativeMap M R hR j u)) :=
  fockSpatialMultiplier_tendsto (fun t => finiteCutoffQuotientCoefficient M R j t)
    (fun n Y => -finiteCutoffDerivativeCoefficient M R j n Y)
    (fun t => finiteCutoffQuotientCoefficient_measurable M R j t)
    (fun n => (finiteCutoffDerivativeCoefficient_measurable M R j n).neg)
    (mul_nonneg (finiteCutoffDerivativeConstant_nonneg M) (inv_nonneg.mpr hR.le))
    (fun t => finiteCutoffQuotientCoefficient_bound M R hR j t)
    (fun n Y => by simpa only [norm_neg] using finiteCutoffDerivativeCoefficient_bound M R hR j n Y)
    (fun t => finiteCutoffQuotientCoefficient_permutation M R j t)
    (fun n τ Y => congrArg Neg.neg (finiteCutoffDerivativeCoefficient_permutation M R j n τ Y))
    (fun n => Eventually.of_forall (fun Y => finiteCutoffQuotientCoefficient_tendsto M R j n Y)) u

end Spatial.Bosons

end
end
