import StrongCoupling.Spatial.Coherent.CoherentRadialCoefficients

/-!
# Coherent First Moments
-/

section

/-! First coherent moments, with the source convention of inner products
linear in the second argument. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal Topology
namespace Spatial.Analysis

private theorem gaussianOccupationAmplitude_conj_raise (n : ℕ) (z : ℂ) :
    z * starRingEnd ℂ (gaussianOccupationAmplitude n z) =
      (Real.sqrt (n+1:ℕ):ℂ) * starRingEnd ℂ (gaussianOccupationAmplitude (n+1) z) := by
  have hf : Real.sqrt (n.factorial:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hn : Real.sqrt (n+1:ℕ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hs : Real.sqrt ((n+1).factorial:ℝ) =
      Real.sqrt (n+1:ℕ) * Real.sqrt (n.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  unfold gaussianOccupationAmplitude
  simp only [map_mul,map_inv₀,map_pow,Complex.conj_ofReal,RingHomCompTriple.comp_apply,RingHom.id_apply]
  rw [hs,Complex.ofReal_mul,pow_succ]
  have hfc : (Real.sqrt (n.factorial:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hnc : (Real.sqrt (n+1:ℕ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  field_simp
  simp only [pow_succ,mul_comm]

private theorem finiteGaussianOccupationAmplitude_conj_raise {d : ℕ} (h : Fin d → ℕ)
    (j : Fin d) (w : Fin d → ℂ) :
    w j * starRingEnd ℂ (finiteGaussianOccupationAmplitude h w) =
      (Real.sqrt (h j+1:ℕ):ℂ) *
        starRingEnd ℂ (finiteGaussianOccupationAmplitude (Function.update h j (h j+1)) w) := by
  classical
  unfold finiteGaussianOccupationAmplitude
  rw [map_prod,map_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have he : (∏ k ∈ Finset.univ.erase j,
      starRingEnd ℂ (gaussianOccupationAmplitude (Function.update h j (h j+1) k) (w k))) =
      ∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (gaussianOccupationAmplitude (h k) (w k)) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [he,← mul_assoc,gaussianOccupationAmplitude_conj_raise]
  ring

private theorem coherentFirstPair_eq {d : ℕ} (r s : Fin d → ℕ) (j : Fin d) (w : Fin d → ℂ) :
    w j * (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) * finiteGaussianOccupationAmplitude s w) =
      (Real.sqrt (r j+1:ℕ):ℂ) * coherentRadialPair 0 (Function.update r j (r j+1)) s w := by
  unfold coherentRadialPair
  rw [pow_zero,one_mul,← mul_assoc,finiteGaussianOccupationAmplitude_conj_raise,mul_assoc]

theorem coherentFirstPair_integrable {d : ℕ} (r s : Fin d → ℕ) (j : Fin d) :
    Integrable (fun w : Fin d → ℂ => w j *
      (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) * finiteGaussianOccupationAmplitude s w)) volume := by
  simp_rw [coherentFirstPair_eq]
  exact (coherentRadialPair_integrable 0 (Function.update r j (r j+1)) s).const_mul _

theorem integral_coherentFirstPair {d : ℕ} (r s : Fin d → ℕ) (j : Fin d) :
    (∫ w : Fin d → ℂ, w j *
      (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) * finiteGaussianOccupationAmplitude s w)) =
      if Function.update r j (r j+1)=s then
        (Real.pi^d:ℂ) * (Real.sqrt (r j+1:ℕ):ℂ) else 0 := by
  classical
  simp_rw [coherentFirstPair_eq]
  rw [integral_const_mul,integral_coherentRadialPair]
  by_cases h : Function.update r j (r j+1)=s
  · rw [ite_eq_left h,ite_eq_left h]
    simp only [Finset.range_zero,Finset.prod_empty,mul_one,Complex.ofReal_pow]
    ring
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem coherent_inner_self (v : E) : Complex.ofReal (‖v‖^2) = ⟪v,v⟫_ℂ := by
  simpa only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow] using
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm

private theorem finiteCoherentFirstMoment_expansion {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) (j : Fin d) :
    (fun w : Fin d → ℂ => w j * Complex.ofReal (‖finiteCoherentExpansion F v w‖^2)) =
      fun w => ∑ r ∈ F, ∑ s ∈ F,
        (w j * (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) *
          finiteGaussianOccupationAmplitude s w)) * ⟪v r,v s⟫_ℂ := by
  funext w
  rw [coherent_inner_self]
  unfold finiteCoherentExpansion
  simp_rw [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- The exact finite residual-valued first moment, including its integrability. -/
theorem finiteCoherentExpansion_first_moment {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) (j : Fin d) :
    Integrable (fun w : Fin d → ℂ => w j * Complex.ofReal (‖finiteCoherentExpansion F v w‖^2)) volume ∧
    (∫ w : Fin d → ℂ, w j * Complex.ofReal (‖finiteCoherentExpansion F v w‖^2)) =
      (Real.pi^d:ℂ) * ∑ r ∈ F,
        if Function.update r j (r j+1) ∈ F then
          (Real.sqrt (r j+1:ℕ):ℂ) * ⟪v r,v (Function.update r j (r j+1))⟫_ℂ else 0 := by
  classical
  rw [finiteCoherentFirstMoment_expansion]
  have hi (r s : Fin d → ℕ) : Integrable (fun w : Fin d → ℂ =>
      (w j * (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) *
        finiteGaussianOccupationAmplitude s w)) * ⟪v r,v s⟫_ℂ) volume :=
    (coherentFirstPair_integrable r s j).mul_const _
  refine ⟨integrable_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ => hi r s)), ?_⟩
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ => hi r s)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_finsetSum _ (fun s _ => hi r s)]
  simp_rw [integral_mul_const,integral_coherentFirstPair]
  by_cases hr : Function.update r j (r j+1) ∈ F
  · simp [hr,mul_assoc]
  · simp [hr]

theorem coherentRadialMeasure_zero (d : ℕ) : coherentRadialMeasure d 0 = volume := by
  simp only [coherentRadialMeasure,coherentRadialDensity,pow_zero]
  change (volume : Measure (Fin d → ℂ)).withDensity (fun _ => (1:ℝ≥0∞)) = volume
  exact withDensity_one

variable [CompleteSpace E]

theorem coherentOccupationEvaluation_first_coefficient {d : ℕ} (r : Fin d → ℕ)
    (j : Fin d) (v : E) (u : lp (fun _ : Fin d → ℕ => E) 2) :
    Integrable (fun w : Fin d → ℂ => w j *
      ⟪finiteGaussianOccupationAmplitude r w • v,coherentOccupationEvaluation w u⟫_ℂ) volume ∧
    (∫ w : Fin d → ℂ, w j *
      ⟪finiteGaussianOccupationAmplitude r w • v,coherentOccupationEvaluation w u⟫_ℂ) =
      (Real.pi^d:ℂ) * (Real.sqrt (r j+1:ℕ):ℂ) *
        ⟪v,u (Function.update r j (r j+1))⟫_ℂ := by
  have he : (fun w : Fin d → ℂ => w j *
      ⟪finiteGaussianOccupationAmplitude r w • v,coherentOccupationEvaluation w u⟫_ℂ) =
      fun w => (Real.sqrt (r j+1:ℕ):ℂ) *
        ⟪finiteGaussianOccupationAmplitude (Function.update r j (r j+1)) w • v,
          coherentOccupationEvaluation w u⟫_ℂ := by
    funext w
    simp only [inner_smul_left]
    rw [← mul_assoc,finiteGaussianOccupationAmplitude_conj_raise,mul_assoc]
  have hi := coherentOccupationEvaluation_radial_coefficient_integrable 0
    (Function.update r j (r j+1)) v u
  have hm := coherentOccupationEvaluation_radial_coefficient 0
    (Function.update r j (r j+1)) v u
  rw [coherentRadialMeasure_zero] at hi hm
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul,hm]
  simp only [coherentRadialOccupationFactor,Finset.range_zero,Finset.prod_empty,mul_one,Complex.ofReal_pow]
  ring

/-- The unnormalized coherent transform into actual Bochner L². -/
def coherentEvaluationL2Map {d : ℕ} :
    lp (fun _ : Fin d → ℕ => E) 2 →L[ℂ] Lp E 2 (volume : Measure (Fin d → ℂ)) :=
  (Real.sqrt (Real.pi^d):ℂ) •
    (coherentResolutionIsometry (E := E) (d := d)).toContinuousLinearMap

theorem coherentEvaluationL2Map_ae {d : ℕ} (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (coherentEvaluationL2Map u : (Fin d → ℂ) → E) =ᵐ[volume]
      fun w => coherentOccupationEvaluation w u := by
  have he : (coherentResolutionIsometry u : (Fin d → ℂ) → E) =ᵐ[volume]
      fun w => (Real.sqrt (Real.pi^d):ℂ)⁻¹ • coherentOccupationEvaluation w u := by
    have he0 := coherentResolutionIsometry_ae u
    change (coherentResolutionIsometry u : (Fin d → ℂ) → E) =ᵐ[volume]
      (fun w => Complex.ofReal ((Real.sqrt (Real.pi^d))⁻¹) • coherentOccupationEvaluation w u) at he0
    simpa only [Complex.ofReal_inv] using he0
  have hs : (Real.sqrt (Real.pi^d):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (pow_pos Real.pi_pos d))
  filter_upwards [he,Lp.coeFn_smul (Real.sqrt (Real.pi^d):ℂ) (coherentResolutionIsometry u)] with w hw hc
  change ((Real.sqrt (Real.pi^d):ℂ) • coherentResolutionIsometry u) w = _
  rw [hc,Pi.smul_apply,hw,smul_smul,mul_inv_cancel₀ hs,one_smul]

theorem coherentOccupationEvaluation_single {d : ℕ} (w : Fin d → ℂ) (h : Fin d → ℕ) (v : E) :
    coherentOccupationEvaluation w (lp.single 2 h v) = finiteGaussianOccupationAmplitude h w • v := by
  classical
  simp [coherentOccupationEvaluation,lp.single_apply,Pi.single_apply]

/-- The partial-number-half occupation criterion supplies the first radial
moment, with the dimension term coming from the Hilbert norm. -/
theorem coherentOccupation_first_radial_summable {d : ℕ}
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ j, h j):ℝ) * ‖u h‖^2)) :
    Summable (fun h => coherentRadialOccupationFactor 1 h * ‖u h‖^2) := by
  have h0 : Summable (fun h => ‖u h‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  have hc := hu.add (h0.mul_left (d:ℝ))
  convert hc using 1
  funext h
  simp only [coherentRadialOccupationFactor,Finset.prod_range_one,Nat.cast_zero,add_zero]
  rw [gaussianOccupationMass_eq,Nat.cast_add]
  push_cast
  ring

/-- Multiplication of coherent evaluation by a mode coordinate is L² on the
exact partial-number-half occupation domain. -/
theorem coherentModeEvaluation_memLp {d : ℕ} (j : Fin d)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) :
    MemLp (fun w : Fin d → ℂ => w j • coherentOccupationEvaluation w u) 2 volume := by
  have hd : 0 < d := (Nat.zero_le j.val).trans_lt j.isLt
  have hi : Integrable (fun w : Fin d → ℂ =>
      (∑ k, ‖w k‖^2) * ‖coherentOccupationEvaluation w u‖^2) volume := by
    simpa only [pow_one] using
      (coherentOccupationEvaluation_radial_of_summable hd 1 u
        (coherentOccupation_first_radial_summable u hu)).1
  have hm := (continuous_apply j).aestronglyMeasurable.smul
    (coherentOccupationEvaluation_memLp u).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply hi.mono' (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards [] with w
  change ‖‖w j • coherentOccupationEvaluation w u‖^2‖ ≤
    (∑ k, ‖w k‖^2) * ‖coherentOccupationEvaluation w u‖^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => sq_nonneg ‖w k‖) (Finset.mem_univ j)) (sq_nonneg _)

private def coherentModeEvaluationLp {d : ℕ} (j : Fin d)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) :
    Lp E 2 (volume : Measure (Fin d → ℂ)) :=
  (coherentModeEvaluation_memLp j u hu).toLp (fun w => w j • coherentOccupationEvaluation w u)

/-- The mixed full first moment. Only the second vector needs the
partial-number-half domain, exactly as required by Cauchy-Schwarz. -/
theorem coherentOccupationEvaluation_first_moment_hasSum {d : ℕ} (j : Fin d)
    (u v : lp (fun _ : Fin d → ℕ => E) 2)
    (hv : Summable (fun h => ((∑ k, h k):ℝ) * ‖v h‖^2)) :
    HasSum (fun h => (Real.sqrt (h j+1:ℕ):ℂ) *
      ⟪u h,v (Function.update h j (h j+1))⟫_ℂ)
      ((Real.pi^d:ℂ)⁻¹ * ∫ w : Fin d → ℂ, w j *
        ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ) := by
  let Z := coherentModeEvaluationLp j v hv
  have hs := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) u).mapL
    (coherentEvaluationL2Map (E := E) (d := d))
  have ht : Filter.Tendsto (fun F : Finset (Fin d → ℕ) =>
      ∑ h ∈ F, coherentEvaluationL2Map (lp.single 2 h (u h))) Filter.atTop
      (𝓝 (coherentEvaluationL2Map u)) := hs
  have hinner : HasSum (fun h => ⟪coherentEvaluationL2Map (lp.single 2 h (u h)),Z⟫_ℂ)
      ⟪coherentEvaluationL2Map u,Z⟫_ℂ := by
    change Filter.Tendsto (fun F : Finset (Fin d → ℕ) =>
      ∑ h ∈ F, ⟪coherentEvaluationL2Map (lp.single 2 h (u h)),Z⟫_ℂ) Filter.atTop _
    simpa only [sum_inner] using ht.inner (𝕜 := ℂ) tendsto_const_nhds
  have hcoeff (h : Fin d → ℕ) : ⟪coherentEvaluationL2Map (lp.single 2 h (u h)),Z⟫_ℂ =
      (Real.pi^d:ℂ) * ((Real.sqrt (h j+1:ℕ):ℂ) *
        ⟪u h,v (Function.update h j (h j+1))⟫_ℂ) := by
    rw [L2.inner_def]
    calc
      _ = ∫ w : Fin d → ℂ, w j *
          ⟪finiteGaussianOccupationAmplitude h w • u h,coherentOccupationEvaluation w v⟫_ℂ := by
        apply integral_congr_ae
        filter_upwards [coherentEvaluationL2Map_ae (lp.single 2 h (u h)),
          (coherentModeEvaluation_memLp j v hv).coeFn_toLp] with w hu hz
        change ⟪coherentEvaluationL2Map (lp.single 2 h (u h)) w,Z w⟫_ℂ = _
        rw [hu,coherentOccupationEvaluation_single,show Z w = w j • coherentOccupationEvaluation w v from hz,
          inner_smul_right]
      _ = _ := by rw [(coherentOccupationEvaluation_first_coefficient h j (u h) v).2]; ring
  have hvalue : ⟪coherentEvaluationL2Map u,Z⟫_ℂ =
      ∫ w : Fin d → ℂ, w j * ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coherentEvaluationL2Map_ae u,(coherentModeEvaluation_memLp j v hv).coeFn_toLp]
      with w hu hz
    change ⟪coherentEvaluationL2Map u w,Z w⟫_ℂ = _
    rw [hu,show Z w = w j • coherentOccupationEvaluation w v from hz,inner_smul_right]
  simp_rw [hcoeff] at hinner
  rw [hvalue] at hinner
  have hπ : (Real.pi^d:ℂ) ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfinal := hinner.mul_left (Real.pi^d:ℂ)⁻¹
  simpa only [← mul_assoc,inv_mul_cancel₀ hπ,one_mul] using hfinal

theorem coherentOccupationEvaluation_first_moment_integrable {d : ℕ} (j : Fin d)
    (u v : lp (fun _ : Fin d → ℕ => E) 2)
    (hv : Summable (fun h => ((∑ k, h k):ℝ) * ‖v h‖^2)) :
    Integrable (fun w : Fin d → ℂ => w j *
      ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ) volume := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (coherentEvaluationL2Map u) (coherentModeEvaluationLp j v hv)
  apply hi.congr
  filter_upwards [coherentEvaluationL2Map_ae u,(coherentModeEvaluation_memLp j v hv).coeFn_toLp]
    with w hu hz
  change ⟪coherentEvaluationL2Map u w,coherentModeEvaluationLp j v hv w⟫_ℂ = _
  rw [hu,show coherentModeEvaluationLp j v hv w = w j • coherentOccupationEvaluation w v from hz,
    inner_smul_right]

/-- Full first moment on the exact partial-number-half occupation domain. -/
theorem coherentOccupationEvaluation_first_moment {d : ℕ} (j : Fin d)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) :
    Integrable (fun w : Fin d → ℂ => w j * Complex.ofReal (‖coherentOccupationEvaluation w u‖^2)) volume ∧
    (Real.pi^d:ℂ)⁻¹ * (∫ w : Fin d → ℂ, w j * Complex.ofReal (‖coherentOccupationEvaluation w u‖^2)) =
      ∑' h, (Real.sqrt (h j+1:ℕ):ℂ) * ⟪u h,u (Function.update h j (h j+1))⟫_ℂ := by
  simp_rw [coherent_inner_self]
  exact ⟨coherentOccupationEvaluation_first_moment_integrable j u u hu,
    (coherentOccupationEvaluation_first_moment_hasSum j u u hu).tsum_eq.symm⟩

end Spatial.Analysis

end
end
