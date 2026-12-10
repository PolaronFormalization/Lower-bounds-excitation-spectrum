import StrongCoupling.Spatial.Coherent.CoherentFirstMoments

/-!
# Coherent Moment Transport
-/

section

/-! Residual-operator and normalization transports of coherent moments. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal Topology
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def coherentResidualCoordinates {d : ℕ} (A : E →L[ℂ] E)
    (u : lp (fun _ : Fin d → ℕ => E) 2) : lp (fun _ : Fin d → ℕ => E) 2 := by
  refine ⟨fun h => A (u h), ?_⟩
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
  have hs : Summable (fun h => ‖u h‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).summable
  have hbound : Summable (fun h => ‖A‖^2 * ‖u h‖^2) := hs.mul_left _
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply hbound.of_nonneg_of_le (fun h => sq_nonneg _)
  intro h
  calc
    ‖A (u h)‖^2 ≤ (‖A‖ * ‖u h‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (u h)) 2
    _ = _ := mul_pow _ _ _

omit [CompleteSpace E] in
private theorem coherentResidualCoordinates_apply {d : ℕ} (A : E →L[ℂ] E)
    (u : lp (fun _ : Fin d → ℕ => E) 2) (h : Fin d → ℕ) :
    coherentResidualCoordinates A u h = A (u h) := rfl

private theorem coherentOccupationEvaluation_residual_operator {d : ℕ} (A : E →L[ℂ] E)
    (u : lp (fun _ : Fin d → ℕ => E) 2) (w : Fin d → ℂ) :
    coherentOccupationEvaluation w (coherentResidualCoordinates A u) = A (coherentOccupationEvaluation w u) := by
  have hs := (coherentOccupationEvaluation_summable w u).hasSum.mapL A
  simp only [map_smul] at hs
  exact (coherentOccupationEvaluation_summable w (coherentResidualCoordinates A u)).hasSum.unique hs

/-- The bounded residual-operator first moment required in the projected
interaction, on the original partial-number-half occupation domain. -/
theorem coherentOccupationEvaluation_residual_first_moment {d : ℕ} (j : Fin d)
    (A : E →L[ℂ] E) (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) :
    Integrable (fun w : Fin d → ℂ => w j *
      ⟪coherentOccupationEvaluation w u,A (coherentOccupationEvaluation w u)⟫_ℂ) volume ∧
    (Real.pi^d:ℂ)⁻¹ * (∫ w : Fin d → ℂ, w j *
      ⟪coherentOccupationEvaluation w u,A (coherentOccupationEvaluation w u)⟫_ℂ) =
      ∑' h, (Real.sqrt (h j+1:ℕ):ℂ) *
        ⟪u h,A (u (Function.update h j (h j+1)))⟫_ℂ := by
  have hi := coherentOccupationEvaluation_first_moment_integrable j
    (coherentResidualCoordinates A.adjoint u) u hu
  have hs := coherentOccupationEvaluation_first_moment_hasSum j
    (coherentResidualCoordinates A.adjoint u) u hu
  simp only [coherentOccupationEvaluation_residual_operator,ContinuousLinearMap.adjoint_inner_left] at hi hs
  simp only [coherentResidualCoordinates_apply,ContinuousLinearMap.adjoint_inner_left] at hs
  exact ⟨hi,hs.tsum_eq.symm⟩

private theorem complexProduct_first_moment_dilation {d : ℕ} (j : Fin d)
    (α : ℝ) (hα : 0 < α) (g : (Fin d → ℂ) → ℂ)
    (hi : Integrable (fun w : Fin d → ℂ => w j * g w) volume) :
    Integrable (fun z : Fin d → ℂ => z j * g (α • z)) volume ∧
      ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j * g (α • z)) =
        (α:ℂ)⁻¹ * ((Real.pi^d:ℂ)⁻¹ * ∫ w : Fin d → ℂ, w j * g w) := by
  let f : (Fin d → ℂ) → ℂ := fun w => w j * g w
  have hc : (α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : (fun z : Fin d → ℂ => z j * g (α • z)) =
      fun z => (α:ℂ)⁻¹ * f (α • z) := by
    funext z
    dsimp [f]
    field_simp
  have hcomp : Integrable (fun z : Fin d → ℂ => f (α • z)) volume :=
    (integrable_comp_smul_iff volume f hα.ne').mpr hi
  rw [he]
  refine ⟨hcomp.const_mul _, ?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,Complex.real_smul] at hdil
  rw [integral_const_mul,hdil]
  change ((α^2/Real.pi)^d:ℂ) * ((α:ℂ)⁻¹ *
    (Complex.ofReal ((α^(2*d))⁻¹) * ∫ w : Fin d → ℂ, f w)) =
      (α:ℂ)⁻¹ * ((Real.pi^d:ℂ)⁻¹ * ∫ w : Fin d → ℂ, f w)
  simp only [Complex.ofReal_inv,Complex.ofReal_pow,div_pow,pow_mul]
  field_simp

/-- Exact alpha-normalized first moment, with absolute integrability. -/
theorem coherentOccupationEvaluation_first_moment_scaled {d : ℕ} (j : Fin d)
    (α : ℝ) (hα : 0 < α) (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) :
    Integrable (fun z : Fin d → ℂ => z j * Complex.ofReal (‖coherentOccupationEvaluation (α • z) u‖^2)) volume ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j * Complex.ofReal (‖coherentOccupationEvaluation (α • z) u‖^2)) =
      (α:ℂ)⁻¹ * ∑' h, (Real.sqrt (h j+1:ℕ):ℂ) *
        ⟪u h,u (Function.update h j (h j+1))⟫_ℂ := by
  have hbase := coherentOccupationEvaluation_first_moment j u hu
  have hscaled := complexProduct_first_moment_dilation j α hα
    (fun w => Complex.ofReal (‖coherentOccupationEvaluation w u‖^2)) hbase.1
  exact ⟨hscaled.1,hscaled.2.trans (congrArg (fun t : ℂ => (α:ℂ)⁻¹*t) hbase.2)⟩

/-- Alpha normalization for the bounded residual-operator interaction moment. -/
theorem coherentOccupationEvaluation_residual_first_moment_scaled {d : ℕ} (j : Fin d)
    (α : ℝ) (hα : 0 < α) (A : E →L[ℂ] E) (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) :
    Integrable (fun z : Fin d → ℂ => z j *
      ⟪coherentOccupationEvaluation (α • z) u,A (coherentOccupationEvaluation (α • z) u)⟫_ℂ) volume ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j *
      ⟪coherentOccupationEvaluation (α • z) u,A (coherentOccupationEvaluation (α • z) u)⟫_ℂ) =
      (α:ℂ)⁻¹ * ∑' h, (Real.sqrt (h j+1:ℕ):ℂ) *
        ⟪u h,A (u (Function.update h j (h j+1)))⟫_ℂ := by
  have hbase := coherentOccupationEvaluation_residual_first_moment j A u hu
  have hscaled := complexProduct_first_moment_dilation j α hα
    (fun w => ⟪coherentOccupationEvaluation w u,A (coherentOccupationEvaluation w u)⟫_ℂ) hbase.1
  exact ⟨hscaled.1,hscaled.2.trans (congrArg (fun t : ℂ => (α:ℂ)⁻¹*t) hbase.2)⟩

/-- Pointwise measurability, needed for the actual coherent probability law,
not merely for representatives of L² equivalence classes. -/
theorem stronglyMeasurable_coherentOccupationEvaluation {d : ℕ}
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    StronglyMeasurable (fun w : Fin d → ℂ => coherentOccupationEvaluation w u) := by
  have hc (F : Finset (Fin d → ℕ)) : Continuous
      (fun w : Fin d → ℂ => finiteCoherentExpansion F (fun h => u h) w) := by
    unfold finiteCoherentExpansion
    exact continuous_finsetSum F (fun h _ =>
      (continuous_finiteGaussianOccupationAmplitude h).smul continuous_const)
  apply stronglyMeasurable_of_tendsto Filter.atTop (fun F => (hc F).stronglyMeasurable)
  exact tendsto_pi_nhds.mpr (fun w => finiteCoherentExpansion_tendsto w u)

private theorem coherentRadialWeight_measurable {d : ℕ} (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    Measurable (fun w : Fin d → ℂ => ENNReal.ofReal
      ((∑ k, ‖w k‖^2)^m * ‖coherentOccupationEvaluation w u‖^2)) := by
  exact (by fun_prop : Measurable (fun w : Fin d → ℂ => (∑ k, ‖w k‖^2)^m)).mul
    ((stronglyMeasurable_coherentOccupationEvaluation u).norm.measurable.pow_const 2) |>.ennreal_ofReal

/-- The full extended radial identity on ordinary complex product volume. -/
theorem coherentOccupationEvaluation_radial_volume_lintegral {d : ℕ} (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (∫⁻ w : Fin d → ℂ, ENNReal.ofReal
      ((∑ k, ‖w k‖^2)^m * ‖coherentOccupationEvaluation w u‖^2)) =
      ENNReal.ofReal (Real.pi^d) *
        ∑' h, ENNReal.ofReal (coherentRadialOccupationFactor m h * ‖u h‖^2) := by
  have he := coherentOccupationEvaluation_radial_lintegral_all m u
  unfold coherentRadialMeasure at he
  rw [lintegral_withDensity_eq_lintegral_mul volume
    ((continuous_coherentRadialDensity m).measurable.coe_nnreal_ennreal)
    (((stronglyMeasurable_coherentOccupationEvaluation u).norm.measurable.pow_const 2).ennreal_ofReal)] at he
  have hf : (fun w : Fin d → ℂ => (coherentRadialDensity m w:ℝ≥0∞) *
      ENNReal.ofReal (‖coherentOccupationEvaluation w u‖^2)) =
      fun w => ENNReal.ofReal ((∑ k, ‖w k‖^2)^m * ‖coherentOccupationEvaluation w u‖^2) := by
    funext w
    rw [ENNReal.ofReal_mul (pow_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) m)]
    have hdens : ENNReal.ofReal ((∑ k, ‖w k‖^2)^m) = (coherentRadialDensity m w:ℝ≥0∞) := by
      change ENNReal.ofReal (↑(coherentRadialDensity m w):ℝ) = (coherentRadialDensity m w:ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [hdens]
  change (∫⁻ w : Fin d → ℂ, (coherentRadialDensity m w:ℝ≥0∞) *
    ENNReal.ofReal (‖coherentOccupationEvaluation w u‖^2)) = _ at he
  rw [hf] at he
  exact he

/-- Exact alpha-normalized extended radial identity. The inverse factor
`ofReal ((alpha^2)^m)` is precisely alpha^(-2m), including infinite moments. -/
theorem coherentOccupationEvaluation_radial_lintegral_scaled {d : ℕ} (m : ℕ)
    (α : ℝ) (hα : 0 < α) (u : lp (fun _ : Fin d → ℕ => E) 2) :
    ENNReal.ofReal ((α^2/Real.pi)^d) *
      (∫⁻ z : Fin d → ℂ, ENNReal.ofReal
        ((∑ k, ‖z k‖^2)^m * ‖coherentOccupationEvaluation (α • z) u‖^2)) =
      (ENNReal.ofReal ((α^2)^m))⁻¹ *
        ∑' h, ENNReal.ofReal (coherentRadialOccupationFactor m h * ‖u h‖^2) := by
  let F : (Fin d → ℂ) → ℝ≥0∞ := fun w => ENNReal.ofReal
    ((∑ k, ‖w k‖^2)^m * ‖coherentOccupationEvaluation w u‖^2)
  let G : (Fin d → ℂ) → ℝ≥0∞ := fun z => ENNReal.ofReal
    ((∑ k, ‖z k‖^2)^m * ‖coherentOccupationEvaluation (α • z) u‖^2)
  let A := ENNReal.ofReal ((α^2/Real.pi)^d)
  let B := ENNReal.ofReal ((α^2)^m)
  let J := ENNReal.ofReal ((α^(2*d))⁻¹)
  let P := ENNReal.ofReal (Real.pi^d)
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hmap := Measure.map_addHaar_smul (volume : Measure (Fin d → ℂ)) hα.ne'
  rw [hd,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hα.le _))] at hmap
  have hsm : Measurable (fun z : Fin d → ℂ => α • z) := by fun_prop
  have hchange := lintegral_map (μ := (volume : Measure (Fin d → ℂ)))
    (coherentRadialWeight_measurable m u) hsm
  rw [hmap,lintegral_smul_measure,smul_eq_mul] at hchange
  have hS (z : Fin d → ℂ) : (∑ k, ‖(α • z) k‖^2) = α^2 * ∑ k, ‖z k‖^2 := by
    simp_rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hα.le,mul_pow]
    rw [Finset.mul_sum]
  have hFG : (fun z : Fin d → ℂ => F (α • z)) = fun z => B * G z := by
    funext z
    change ENNReal.ofReal ((∑ k, ‖(α • z) k‖^2)^m *
      ‖coherentOccupationEvaluation (α • z) u‖^2) =
      ENNReal.ofReal ((α^2)^m) * ENNReal.ofReal
        ((∑ k, ‖z k‖^2)^m * ‖coherentOccupationEvaluation (α • z) u‖^2)
    rw [hS,mul_pow,mul_assoc,ENNReal.ofReal_mul (pow_nonneg (sq_nonneg α) m)]
  change J * (∫⁻ w, F w) = ∫⁻ z : Fin d → ℂ, F (α • z) at hchange
  rw [hFG,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hchange
  have hfull : (∫⁻ w, F w) = P *
      ∑' h, ENNReal.ofReal (coherentRadialOccupationFactor m h * ‖u h‖^2) :=
    coherentOccupationEvaluation_radial_volume_lintegral m u
  have hAJ : A*J*P = 1 := by
    dsimp [A,J,P]
    rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg (sq_nonneg α) Real.pi_pos.le) d),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (div_nonneg (sq_nonneg α) Real.pi_pos.le) d)
        (inv_nonneg.mpr (pow_nonneg hα.le _)))]
    have hreal : (α^2/Real.pi)^d * (α^(2*d))⁻¹ * Real.pi^d = 1 := by
      rw [div_pow,pow_mul]
      have ha : (α^2)^d ≠ 0 := pow_ne_zero d (pow_ne_zero 2 hα.ne')
      have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
      field_simp
    rw [hreal,ENNReal.ofReal_one]
  have hB0 : B ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (sq_pos_of_pos hα) m))
  have hBtop : B ≠ ∞ := ENNReal.ofReal_ne_top
  change A * (∫⁻ z, G z) = B⁻¹ * _
  calc
    _ = A * (B⁻¹ * (B * ∫⁻ z, G z)) := by
      rw [← mul_assoc (B⁻¹),ENNReal.inv_mul_cancel hB0 hBtop,one_mul]
    _ = A * (B⁻¹ * (J * ∫⁻ w, F w)) := by rw [hchange]
    _ = (A*J*P) * (B⁻¹ *
        ∑' h, ENNReal.ofReal (coherentRadialOccupationFactor m h * ‖u h‖^2)) := by
      rw [hfull]
      ac_rfl
    _ = _ := by rw [hAJ,one_mul]

private theorem coherentOccupationRaise_injective {d : ℕ} (j : Fin d) :
    Function.Injective (fun h : Fin d → ℕ => Function.update h j (h j+1)) := by
  intro h k he
  funext l
  have hl := congrFun he l
  by_cases hlj : l=j
  · subst l
    simpa only [Function.update_self,Nat.add_right_cancel_iff] using hl
  · simpa only [Function.update_of_ne hlj] using hl

/-- The canonical annihilation vector in the existing residual Hilbert sum.
Its domain is precisely the source partial-number-half moment. -/
def coherentOccupationAnnihilationVector {d : ℕ} (j : Fin d)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) :
    lp (fun _ : Fin d → ℕ => E) 2 := by
  refine ⟨fun h => (Real.sqrt (h j+1:ℕ):ℂ) • u (Function.update h j (h j+1)), ?_⟩
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
  have hs : Summable (fun h : Fin d → ℕ =>
      (∑ k, (Function.update h j (h j+1) k:ℝ)) * ‖u (Function.update h j (h j+1))‖^2) := by
    simpa only [Function.comp_def] using hu.comp_injective (coherentOccupationRaise_injective j)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  apply hs.of_nonneg_of_le (fun h => sq_nonneg _)
  intro h
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hle : (Function.update h j (h j+1) j:ℝ) ≤
      ∑ k, (Function.update h j (h j+1) k:ℝ) := Finset.single_le_sum
    (fun k _ => Nat.cast_nonneg (Function.update h j (h j+1) k)) (Finset.mem_univ j)
  simpa only [Function.update_self] using hle

@[simp] theorem coherentOccupationAnnihilationVector_apply {d : ℕ} (j : Fin d)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) (h : Fin d → ℕ) :
    coherentOccupationAnnihilationVector j u hu h =
      (Real.sqrt (h j+1:ℕ):ℂ) • u (Function.update h j (h j+1)) := rfl

/-- The full first moment as an actual Hilbert pairing on every residual
Hilbert sum, rather than only as a coefficient series. -/
theorem coherentOccupationEvaluation_first_moment_inner {d : ℕ} (j : Fin d)
    (u v : lp (fun _ : Fin d → ℕ => E) 2)
    (hv : Summable (fun h => ((∑ k, h k):ℝ) * ‖v h‖^2)) :
    Integrable (fun w : Fin d → ℂ => w j *
      ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ) volume ∧
    (Real.pi^d:ℂ)⁻¹ * (∫ w : Fin d → ℂ, w j *
      ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ) =
        ⟪u,coherentOccupationAnnihilationVector j v hv⟫_ℂ := by
  have hp : ⟪u,coherentOccupationAnnihilationVector j v hv⟫_ℂ =
      ∑' h, (Real.sqrt (h j+1:ℕ):ℂ) * ⟪u h,v (Function.update h j (h j+1))⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    simp only [coherentOccupationAnnihilationVector_apply,inner_smul_right]
  exact ⟨coherentOccupationEvaluation_first_moment_integrable j u v hv,
    (coherentOccupationEvaluation_first_moment_hasSum j u v hv).tsum_eq.symm.trans hp.symm⟩

theorem coherentOccupationAnnihilationVector_pairing {d : ℕ} (j : Fin d)
    (u v : lp (fun _ : Fin d → ℕ => E) 2)
    (hv : Summable (fun h => ((∑ k, h k):ℝ) * ‖v h‖^2)) :
    ⟪u,coherentOccupationAnnihilationVector j v hv⟫_ℂ =
      ∑' h, (Real.sqrt (h j+1:ℕ):ℂ) * ⟪u h,v (Function.update h j (h j+1))⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  simp only [coherentOccupationAnnihilationVector_apply,inner_smul_right]

/-- Alpha-normalized full first moment as the actual annihilation pairing
on an arbitrary residual Hilbert sum. -/
theorem coherentOccupationEvaluation_first_moment_inner_scaled {d : ℕ} (j : Fin d)
    (α : ℝ) (hα : 0 < α) (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => ((∑ k, h k):ℝ) * ‖u h‖^2)) :
    Integrable (fun z : Fin d → ℂ => z j * Complex.ofReal (‖coherentOccupationEvaluation (α • z) u‖^2)) volume ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j * Complex.ofReal (‖coherentOccupationEvaluation (α • z) u‖^2)) =
      (α:ℂ)⁻¹ * ⟪u,coherentOccupationAnnihilationVector j u hu⟫_ℂ := by
  have he := coherentOccupationEvaluation_first_moment_scaled j α hα u hu
  rw [← coherentOccupationAnnihilationVector_pairing j u u hu] at he
  exact he

end Spatial.Analysis

end
end
