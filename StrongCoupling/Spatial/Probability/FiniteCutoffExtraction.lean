import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.PhononMomentum
import StrongCoupling.Spatial.Fourier.TensorUnitaries
import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Finite Cutoff Extraction
-/

section

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis
instance (q : Spatial.EuclideanSpace3) (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] : IsFiniteMeasure (translatedProbabilityMeasure q ν) := by
  unfold translatedProbabilityMeasure
  infer_instance

theorem boundedLipschitzOrbitDistance_range_bdd_finite (ref ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] [IsFiniteMeasure ν] :
    BddBelow (Set.range (fun q : Spatial.EuclideanSpace3 =>
      boundedLipschitzDistance ν (translatedProbabilityMeasure q ref))) := by
  refine ⟨0,?_⟩
  rintro _ ⟨q,rfl⟩
  exact boundedLipschitzDistance_nonneg_finite _ _

theorem boundedLipschitzOrbitDistance_le_finite (ref ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref ν ≤ boundedLipschitzDistance ν (translatedProbabilityMeasure q ref) :=
  csInf_le (boundedLipschitzOrbitDistance_range_bdd_finite ref ν) (Set.mem_range_self q)

theorem boundedLipschitzOrbitDistance_nonneg_finite (ref ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] [IsFiniteMeasure ν] : 0 ≤ boundedLipschitzOrbitDistance ref ν := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨q,rfl⟩
  exact boundedLipschitzDistance_nonneg_finite _ _

theorem boundedLipschitzOrbitDistance_lipschitz_finite (ref ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] [IsFiniteMeasure ν] [IsFiniteMeasure σ] :
    |boundedLipschitzOrbitDistance ref ν-boundedLipschitzOrbitDistance ref σ| ≤
      boundedLipschitzDistance ν σ := by
  have hstep (ν σ : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] [IsFiniteMeasure σ] :
      boundedLipschitzOrbitDistance ref ν-boundedLipschitzDistance ν σ ≤ boundedLipschitzOrbitDistance ref σ := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q,rfl⟩
    have hi := boundedLipschitzOrbitDistance_le_finite ref ν q
    have ht := boundedLipschitzDistance_triangle_finite ν σ (translatedProbabilityMeasure q ref)
    linarith only [hi,ht]
  have h1 := hstep ν σ
  have h2 := hstep σ ν
  rw [boundedLipschitzDistance_symm σ ν] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

/-- The mass error and normalized probability-distance contribution are
separate, exactly as in the source full-space concentration argument. -/
theorem boundedLipschitzDistance_mass_change (ν σ : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] (c d : ℝ≥0) :
    boundedLipschitzDistance (c • ν) (d • σ) ≤ |(c:ℝ)-(d:ℝ)|+(d:ℝ)*boundedLipschitzDistance ν σ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  dsimp only
  rw [integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  simp only [NNReal.smul_def,smul_eq_mul]
  calc
    _ = |((c:ℝ)-(d:ℝ))*(∫ x, f x ∂ν)+(d:ℝ)*((∫ x, f x ∂ν)-(∫ x, f x ∂σ))| := by
      congr 1
      ring
    _ ≤ |((c:ℝ)-(d:ℝ))*(∫ x, f x ∂ν)|+|(d:ℝ)*((∫ x, f x ∂ν)-(∫ x, f x ∂σ))| := abs_add_le _ _
    _ = |(c:ℝ)-(d:ℝ)| * |∫ x, f x ∂ν|+(d:ℝ)*|(∫ x, f x ∂ν)-(∫ x, f x ∂σ)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg d.coe_nonneg]
    _ ≤ _ := add_le_add
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (f.abs_integral_le_one ν) (abs_nonneg ((c:ℝ)-(d:ℝ))))
      (mul_le_mul_of_nonneg_left (boundedLipschitzDistance_test_le ν σ f) d.coe_nonneg)

theorem translatedProbabilityMeasure_smul (ref : Measure Spatial.EuclideanSpace3)
    (q : Spatial.EuclideanSpace3) (d : ℝ≥0) :
    translatedProbabilityMeasure q (d • ref) = d • translatedProbabilityMeasure q ref := by
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  exact Measure.map_smul d hq.aemeasurable

theorem boundedLipschitzOrbitDistance_mass_change (ref ν : Measure Spatial.EuclideanSpace3)
    [IsProbabilityMeasure ref] [IsProbabilityMeasure ν] (c d : ℝ≥0) (hd : 0 < (d:ℝ)) :
    boundedLipschitzOrbitDistance (d • ref) (c • ν) ≤
      |(c:ℝ)-(d:ℝ)|+(d:ℝ)*boundedLipschitzOrbitDistance ref ν := by
  have hl : (boundedLipschitzOrbitDistance (d • ref) (c • ν)-|(c:ℝ)-(d:ℝ)|)/(d:ℝ) ≤
      boundedLipschitzOrbitDistance ref ν := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q,rfl⟩
    apply (div_le_iff₀ hd).mpr
    have hi := boundedLipschitzOrbitDistance_le_finite (d • ref) (c • ν) q
    rw [translatedProbabilityMeasure_smul] at hi
    have ht := boundedLipschitzDistance_mass_change ν (translatedProbabilityMeasure q ref) c d
    linarith only [hi,ht]
  have hh := (div_le_iff₀ hd).mp hl
  linarith only [hh]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem pi_nnreal_smul_constant (k : ℕ) (c : ℝ≥0) (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] :
    Measure.pi (fun _ : Fin k => c • ν) = c^k • Measure.pi (fun _ : Fin k => ν) := by
  classical
  apply Measure.pi_eq
  intro s hs
  change ((c^k:ℝ≥0):ℝ≥0∞)*(Measure.pi (fun _ : Fin k => ν) (Set.pi univ s)) =
    ∏ j : Fin k, (c:ℝ≥0∞)*ν (s j)
  rw [Measure.pi_pi,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.coe_pow]

theorem densityPolynomialObservable_smul {k : ℕ} (F : Coordinates k → ℝ)
    (c : ℝ≥0) (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable F (c • ν) = (c:ℝ)^k*densityPolynomialObservable F ν := by
  unfold densityPolynomialObservable
  rw [pi_nnreal_smul_constant,integral_smul_nnreal_measure]
  simp only [NNReal.coe_pow,NNReal.smul_def,smul_eq_mul]

theorem densityPolynomialObservable_one (k : ℕ) (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable (fun _ : Coordinates k => (1:ℝ)) ν = (ν.real univ)^k := by
  unfold densityPolynomialObservable
  simp only [integral_const,smul_eq_mul,mul_one]
  rw [Measure.real,Measure.pi_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  rfl

theorem fieldDensityPolynomial_one (k : ℕ) (f : Spatial.OnePhonon) :
    fieldDensityPolynomial (fun _ : Coordinates k => (1:ℝ)) f = (‖f‖^2)^k := by
  rw [fieldDensityPolynomial,densityPolynomialObservable_one,fieldDensityMeasure_mass]

/-- Translation covariance of the actual original field-density measure,
proved from its original L2 representative and Haar change of variables. -/
theorem fieldDensityMeasure_translation (f : Spatial.OnePhonon) (q : Spatial.EuclideanSpace3) :
    fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q f) = translatedProbabilityMeasure q (fieldDensityMeasure f) := by
  let w := fun x : Spatial.EuclideanSpace3 => ENNReal.ofReal (‖f (x-q)‖^2)
  have hw0 : Measurable (fun x : Spatial.EuclideanSpace3 => ENNReal.ofReal (‖f x‖^2)) :=
    ENNReal.continuous_ofReal.measurable.comp ((Lp.stronglyMeasurable f).norm.measurable.pow_const 2)
  have hw : Measurable w := hw0.comp (continuous_id.sub continuous_const).measurable
  have hL : fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q f) = volume.withDensity w := by
    unfold fieldDensityMeasure
    apply withDensity_congr_ae
    filter_upwards [StrongCoupling.Analysis.Sobolev.lpTranslation_ae 2 q f] with x hx
    rw [hx]
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  apply Measure.ext
  intro s hs
  rw [hL,withDensity_apply _ hs,translatedProbabilityMeasure,Measure.map_apply hq hs,
    fieldDensityMeasure,withDensity_apply _ (hq hs)]
  have he := (space_translation_preserving q).setLIntegral_comp_preimage hs hw
  simpa only [w,add_sub_cancel_right] using he.symm

theorem densityPolynomialObservable_translation_invariant {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (hInv : ∀ (Y : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => Y i+q) = F Y)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    densityPolynomialObservable F (translatedProbabilityMeasure q ν) = densityPolynomialObservable F ν := by
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  have hAll : Measurable (fun Y : Coordinates k => fun i => Y i+q) :=
    Measurable.of_eval (fun i => (measurable_pi_apply i).add measurable_const)
  have hpi : Measure.pi (fun _ : Fin k => translatedProbabilityMeasure q ν) =
      Measure.map (fun Y : Coordinates k => fun i => Y i+q) (Measure.pi (fun _ : Fin k => ν)) :=
    (Measure.pi_map_pi (μ := fun _ : Fin k => ν) (f := fun _ : Fin k => fun x : Spatial.EuclideanSpace3 => x+q)
      (fun _ => hq.aemeasurable)).symm
  unfold densityPolynomialObservable
  rw [hpi,integral_map hAll.aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (fun Y => hInv Y q))

theorem fieldDensityPolynomial_translation_invariant {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (hInv : ∀ (Y : Coordinates k) (q : Spatial.EuclideanSpace3), F (fun i => Y i+q) = F Y)
    (f : Spatial.OnePhonon) (q : Spatial.EuclideanSpace3) :
    fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q f) = fieldDensityPolynomial F f := by
  change densityPolynomialObservable F (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q f)) =
    densityPolynomialObservable F (fieldDensityMeasure f)
  rw [fieldDensityMeasure_translation,densityPolynomialObservable_translation_invariant F hF hInv]

theorem pekarDensityPolynomial_probability {k : ℕ} (F : Coordinates k → ℝ) :
    fieldDensityPolynomial F StrongCoupling.Pekar.centeredField =
      (‖StrongCoupling.Pekar.centeredField‖^2)^k*densityPolynomialObservable F pekarProbabilityDensity := by
  rw [fieldDensityPolynomial,pekarDensityMeasure_eq_mass_smul_probability,densityPolynomialObservable_smul]
  simp only [NNReal.coe_pow,coe_nnNorm]

end Spatial.Analysis

end
end

section

/-! The k-fold extraction on actual finite-number states. Its
output is a finite L² family of the original configuration sectors, indexed
by the remaining particle number. There is no new Fock carrier. Components
above the cutoff vanish, so this finite representation is exact. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Spatial.Bosons

/-- Exact alpha scaling and occupation factorial of the k-fold extraction. -/
def finiteExtractionCoefficient (α : ℝ) (k m : ℕ) : ℝ :=
  α⁻¹^k * Real.sqrt ((m+k).descFactorial k : ℝ)

/-- Extract k particles from the original sectors, keeping their concrete
configuration coordinates. The last k slots are the extracted variables. -/
def finiteCutoffExtraction (α : ℝ) (k N : ℕ) :
    BosonicFockSpace →L[ℂ] PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+k)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun m : Fin (N+1) => AmbientSector (m.val+k))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun m : Fin (N+1) =>
      ((finiteExtractionCoefficient α k m.val : ℝ) : ℂ) • SpatialInteraction.physicalSectorMap (m.val+k)))

theorem finiteCutoffExtraction_apply (α : ℝ) (k N : ℕ) (u : BosonicFockSpace)
    (m : Fin (N+1)) :
    finiteCutoffExtraction α k N u m =
      ((finiteExtractionCoefficient α k m.val : ℝ) : ℂ) •
        SpatialInteraction.physicalSector (m.val+k) (u (m.val+k)) := rfl

/-- Exact norm of the manuscript extraction, with no particle-number estimate. -/
theorem finiteCutoffExtraction_norm_sq (α : ℝ) (k N : ℕ) (u : BosonicFockSpace) :
    ‖finiteCutoffExtraction α k N u‖^2 =
      α⁻¹^(2*k) * ∑ m : Fin (N+1), ((m.val+k).descFactorial k : ℝ) * ‖u (m.val+k)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [finiteCutoffExtraction_apply,norm_smul,LinearIsometry.norm_map,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold finiteExtractionCoefficient
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul]
  simp only [Nat.mul_comm,mul_assoc]

/-- The exact factorial ratio appearing in the manuscript's extraction. -/
theorem extraction_descFactorial_eq_factorial_ratio (m k : ℕ) :
    ((m+k).descFactorial k : ℝ) = ((m+k).factorial : ℝ)/(m.factorial : ℝ) := by
  have hn : k ≤ m+k := by omega
  have he := Nat.factorial_mul_descFactorial hn
  have hr : (m.factorial : ℝ)*((m+k).descFactorial k : ℝ) = ((m+k).factorial : ℝ) := by
    exact_mod_cast (show m.factorial*(m+k).descFactorial k = (m+k).factorial by simpa using he)
  apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero m : (m.factorial : ℝ) ≠ 0)).mpr
  simpa only [mul_comm] using hr

private theorem scaled_descFactorial_le (α C : ℝ) (n k : ℕ) (hα : 0 < α)
    (hn : (n:ℝ) ≤ C*α^2) : α⁻¹^(2*k)*(n.descFactorial k : ℝ) ≤ C^k := by
  have hd : (n.descFactorial k : ℝ) ≤ (n:ℝ)^k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hr : (n:ℝ)/α^2 ≤ C := (div_le_iff₀ (sq_pos_of_pos hα)).mpr hn
  calc
    _ ≤ α⁻¹^(2*k)*(n:ℝ)^k := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = ((n:ℝ)/α^2)^k := by
      rw [pow_mul,←mul_pow]
      congr 1
      simp only [inv_pow,div_eq_mul_inv,mul_comm]
    _ ≤ C^k := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hr k

/-- Selecting distinct original particle-number sectors does not increase mass. -/
theorem sum_shifted_sector_norm_sq_le (k N : ℕ) (u : BosonicFockSpace) :
    (∑ m : Fin (N+1), ‖u (m.val+k)‖^2) ≤ ‖u‖^2 := by
  classical
  let t : Fin (N+1) → ℕ := fun m => m.val+k
  have ht : Function.Injective t := by
    intro i j hij
    apply Fin.ext
    exact Nat.add_right_cancel hij
  have hs : Summable (fun n : ℕ => ‖u n‖^2) :=
    (Spatial.Analysis.memℓp_two_iff_sq _).mp (lp.memℓp u)
  calc
    _ = ∑ n ∈ Finset.univ.image t, ‖u n‖^2 := by
      symm
      apply Finset.sum_image
      intro i hi j hj hij
      exact ht hij
    _ ≤ ∑' n : ℕ, ‖u n‖^2 := hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ = ‖u‖^2 := (carrier_norm_sq u).symm

/-- Sharp extraction norm on the actual particle cutoff, before any projection. -/
theorem finiteCutoffExtraction_norm_sq_le (α C : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    ‖finiteCutoffExtraction α k N u‖^2 ≤ C^k*‖u‖^2 := by
  classical
  rw [finiteCutoffExtraction_norm_sq,Finset.mul_sum]
  calc
    _ ≤ ∑ m : Fin (N+1), C^k*‖u (m.val+k)‖^2 := by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hn : m.val+k ≤ N
      · have hc := scaled_descFactorial_le α C (m.val+k) k hα
          ((Nat.cast_le.mpr hn).trans hN)
        calc
          _ = (α⁻¹^(2*k)*((m.val+k).descFactorial k : ℝ))*‖u (m.val+k)‖^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      · have hz : u (m.val+k) = 0 := by
          have he := congrArg (fun v : BosonicFockSpace => v (m.val+k)) hu
          rw [cutoff_apply,ite_eq_right hn] at he
          exact he.symm
        simp only [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,le_refl]
    _ = C^k*(∑ m : Fin (N+1), ‖u (m.val+k)‖^2) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_shifted_sector_norm_sq_le k N u) (pow_nonneg hC _)

/-- The extraction estimate on the original electron/Fock state, via the
existing L² amplification, without additional form-domain assumptions. -/
theorem finiteCutoffExtraction_electron_norm_sq_le (α C : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (u : ElectronPhononSpace) (hu : (cutoff Sector N).compLpL 2 volume u = u) :
    ‖(finiteCutoffExtraction α k N).compLpL 2 volume u‖^2 ≤ C^k*‖u‖^2 := by
  let A := (finiteCutoffExtraction α k N).compLpL 2 volume u
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => ‖A x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp A).aestronglyMeasurable).mp (Lp.memLp A)
  have hj : Integrable (fun x : Spatial.EuclideanSpace3 => ‖u x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hc := (cutoff Sector N).coeFn_compLpL u
  rw [hu] at hc
  have hp : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖A x‖^2 ≤ C^k*‖u x‖^2 := by
    filter_upwards [(finiteCutoffExtraction α k N).coeFn_compLpL u,hc] with x ha hx
    rw [ha]
    exact finiteCutoffExtraction_norm_sq_le α C k N hα hC hN (u x) hx.symm
  calc
    _ = ∫ x : Spatial.EuclideanSpace3, ‖A x‖^2 := Spatial.Analysis.l2_norm_sq (𝕜 := ℂ) A
    _ ≤ ∫ x : Spatial.EuclideanSpace3, C^k*‖u x‖^2 := integral_mono_ae hi (hj.const_mul _) hp
    _ = _ := by rw [integral_const_mul,←Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)]

/-- The concrete extraction coefficient obeys the original cutoff scaling. -/
theorem finiteExtractionCoefficient_sq_le (α C : ℝ) (k m : ℕ) (hα : 0 < α)
    (hm : ((m+k:ℕ):ℝ) ≤ C*α^2) : (finiteExtractionCoefficient α k m)^2 ≤ C^k := by
  rw [finiteExtractionCoefficient,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul]
  simpa only [Nat.mul_comm] using scaled_descFactorial_le α C (m+k) k hα hm

end Spatial.Bosons

end
end
