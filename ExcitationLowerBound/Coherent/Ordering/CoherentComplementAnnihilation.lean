import ExcitationLowerBound.Coherent.Measure.CoherentProjectedPotentialResolution
import ExcitationLowerBound.Coherent.Measure.MomentumCubeCoherentBasis
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Coherent.FiniteModeComplementNumberResolution
import StrongCoupling.Spatial.Fourier.ConfigurationTranslations

/-!
# Coherent Complement Annihilation
-/

section

/-! First moments for the same original coherent law used in the energy budget. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

private theorem boundedMultiplier_one_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (v : Lp E 2 (volume : Measure Spatial.EuclideanSpace3)) :
    boundedMultiplier (fun _ : Spatial.EuclideanSpace3 => (1:ℂ)) measurable_const
      (Filter.Eventually.of_forall (fun _ => le_rfl : ∀ _x : Spatial.EuclideanSpace3, ‖(1:ℂ)‖ ≤ ‖(1:ℂ)‖)) v = v := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae (fun _ : Spatial.EuclideanSpace3 => (1:ℂ))
    measurable_const (Filter.Eventually.of_forall (fun _ => le_rfl :
      ∀ _x : Spatial.EuclideanSpace3, ‖(1:ℂ)‖ ≤ ‖(1:ℂ)‖)) v] with x hx
  simpa only [one_smul] using hx.symm

theorem finiteModeCoherentEvaluation_electron_scalar_first_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (j : Fin d) :
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    Integrable (fun z : Fin d → ℂ => z j *
      ((‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2 : ℝ) : ℂ)) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j *
      ((‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2 : ℝ) : ℂ)) =
      (α:ℂ)⁻¹ * ⟪Y,(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U⟫_ℂ := by
  have hm := finiteModeCoherentEvaluation_electron_annihilation_first_moment b α hα N U hU j
    (fun _ => (1:ℂ)) measurable_const
    (Filter.Eventually.of_forall (fun _ => le_rfl :
      ∀ _x : Spatial.EuclideanSpace3, ‖(1:ℂ)‖ ≤ ‖(1:ℂ)‖))
  have hself (v : Lp (complementOccupationFock b) 2
      (volume : Measure Spatial.EuclideanSpace3)) : ⟪v,v⟫_ℂ = (‖v‖^2 : ℝ) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (RCLike.ofReal_pow (K := ℂ) ‖v‖ 2).symm
  simp only [boundedMultiplier_one_apply,hself] at hm
  exact hm

/-- Exact finite linear first moment, retaining the original modal annihilators. -/
theorem finiteModeCoherentEvaluation_electron_linear_first_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (c : Fin d → ℂ) :
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    Integrable (fun z : Fin d → ℂ => (∑ j, c j*z j) *
      ((‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2 : ℝ) : ℂ)) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, (∑ j, c j*z j) *
      ((‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2 : ℝ) : ℂ)) =
      (α:ℂ)⁻¹ * ∑ j : Fin d, c j *
        ⟪Y,(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U⟫_ℂ := by
  classical
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let F (j : Fin d) (z : Fin d → ℂ) := z j *
    ((‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2 : ℝ) : ℂ)
  have hm (j : Fin d) := finiteModeCoherentEvaluation_electron_scalar_first_moment b α hα N U hU j
  have hi (j : Fin d) : Integrable (F j) := (hm j).1
  have he (z : Fin d → ℂ) : (∑ j, c j*z j) *
      ((‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2 : ℝ) : ℂ) =
      ∑ j, c j*F j z := by simp only [Finset.sum_mul,F,mul_assoc]
  have hsum := integrable_finsetSum Finset.univ (fun j _ => (hi j).const_mul (c j))
  refine ⟨hsum.congr (Eventually.of_forall (fun z => (he z).symm)),?_⟩
  calc
    _ = ((α^2/Real.pi)^d:ℂ) * (∫ z, ∑ j, c j*F j z) :=
      congrArg (fun r : ℂ => ((α^2/Real.pi)^d:ℂ)*r)
        (integral_congr_ae (Eventually.of_forall he))
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (c j))]
      simp_rw [integral_const_mul]
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = c j * (((α^2/Real.pi)^d:ℂ) * ∫ z, F j z) := by ring
        _ = _ := by rw [(hm j).2]; ring

/-- Original coherent mass resolution on an arbitrary actual cutoff state. -/
theorem finiteModeCoherentEvaluation_electron_mass
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (Y : ElectronPhononSpace) (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    Integrable (fun z : Fin d → ℂ =>
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ,
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2) = ‖Y‖^2 := by
  have hm := finiteCoherentExpansion_resolution_scaled α hα (finiteModeHardOccupations d N)
    (fun p => (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y)
  simp_rw [←finiteModeCoherentEvaluation_electron_eq_finite b N α _ Y hY] at hm
  rw [finiteModeElectronCoefficient_cutoff_norm_sq b N Y hY] at hm
  exact hm

/-- The real linear moment with the same coherent weight and actual modes. -/
theorem finiteModeCoherentEvaluation_electron_real_first_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (c : Fin d → ℂ) :
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    Integrable (fun z : Fin d → ℂ => (∑ j, c j*z j).re *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, c j*z j).re *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2) =
      α⁻¹ * (∑ j : Fin d, c j *
        ⟪Y,(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U⟫_ℂ).re := by
  have hm := finiteModeCoherentEvaluation_electron_linear_first_moment b α hα N U hU c
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let F (z : Fin d → ℂ) := (∑ j, c j*z j) *
    ((‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2 : ℝ) : ℂ)
  have hi : Integrable F := hm.1
  have he (z : Fin d → ℂ) : (F z).re = (∑ j, c j*z j).re *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2 := by
    simp only [F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hr : (∫ z, (F z).re) = (∫ z, F z).re := integral_re hi
  refine ⟨hi.re.congr (Eventually.of_forall he),?_⟩
  have hs : ((α^2/Real.pi)^d:ℂ) = (((α^2/Real.pi)^d:ℝ):ℂ) := by push_cast; rfl
  have hq := congrArg Complex.re hm.2
  rw [hs,←Complex.ofReal_inv] at hq
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hq
  calc
    _ = (α^2/Real.pi)^d * (∫ z, (F z).re) :=
      congrArg (fun r : ℝ => (α^2/Real.pi)^d*r)
        (integral_congr_ae (Eventually.of_forall (fun z => (he z).symm)))
    _ = _ := by rw [hr]; exact hq

/-- Exact shifted squared norm before the outer localization integral. -/
theorem finiteModeCoherentEvaluation_electron_shifted_norm_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (h : OneBoson) :
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    Integrable (fun z : Fin d → ℂ => ‖(∑ j, z j • b (Sum.inl j))-h‖^2 *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖(∑ j, z j • b (Sum.inl j))-h‖^2 *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2) =
      (α^2)⁻¹ * ((∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) +
        (d:ℝ)*‖Y‖^2) + ‖h‖^2*‖Y‖^2 - 2*α⁻¹ *
        (∑ j : Fin d, ⟪h,b (Sum.inl j)⟫_ℂ *
          ⟪Y,(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U⟫_ℂ).re := by
  classical
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let S (z : Fin d → ℂ) := ∑ j, z j • b (Sum.inl j)
  let w (z : Fin d → ℂ) := ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2
  let R (z : Fin d → ℂ) := (∑ j, ⟪h,b (Sum.inl j)⟫_ℂ*z j).re*w z
  have hm := finiteModeCoherentEvaluation_electron_mass b α hα N Y hU
  have h2 := finiteModeCoherentEvaluation_electron_second_moment b α hα N U hU
  have h1 := finiteModeCoherentEvaluation_electron_real_first_moment b α hα N U hU
    (fun j => ⟪h,b (Sum.inl j)⟫_ℂ)
  have hw : Integrable w := hm.1
  have hR : Integrable R := h1.1
  have he (z : Fin d → ℂ) : ‖S z-h‖^2*w z =
      (∑ j, ‖z j‖^2)*w z + ‖h‖^2*w z - 2*R z := by
    have hn : ‖S z‖^2 = ∑ j, ‖z j‖^2 :=
      (b.orthonormal.comp (fun j : Fin d => Sum.inl j) Sum.inl_injective).orthogonalFamily.norm_sum z Finset.univ
    have hc : ⟪h,S z⟫_ℂ = ∑ j, ⟪h,b (Sum.inl j)⟫_ℂ*z j := by
      simp only [S,inner_sum,inner_smul_right,mul_comm]
    have hh : ‖S z-h‖^2 = (∑ j, ‖z j‖^2)+‖h‖^2 -
        2*(∑ j, ⟪h,b (Sum.inl j)⟫_ℂ*z j).re := by
      rw [norm_sub_sq (𝕜 := ℂ),hn,inner_re_symm (𝕜 := ℂ),hc]
      simp only [RCLike.re_eq_complex_re]
      ring
    rw [hh]
    dsimp only [R]
    ring
  have hi := (h2.1.add (hw.const_mul (‖h‖^2))).sub (hR.const_mul 2)
  refine ⟨hi.congr (Eventually.of_forall (fun z => (he z).symm)),?_⟩
  have hint : (∫ z, ‖S z-h‖^2*w z) =
      (∫ z, (∑ j, ‖z j‖^2)*w z) + ‖h‖^2*(∫ z, w z) - 2*(∫ z, R z) := by
    calc
      _ = ∫ z, ((∑ j, ‖z j‖^2)*w z + ‖h‖^2*w z) - 2*R z :=
        integral_congr_ae (Eventually.of_forall he)
      _ = (∫ z, (∑ j, ‖z j‖^2)*w z + ‖h‖^2*w z) - ∫ z, 2*R z :=
        integral_sub (h2.1.add (hw.const_mul _)) (hR.const_mul _)
      _ = ((∫ z, (∑ j, ‖z j‖^2)*w z) + ∫ z, ‖h‖^2*w z) - ∫ z, 2*R z :=
        congrArg (fun r : ℝ => r - ∫ z, 2*R z) (integral_add h2.1 (hw.const_mul _))
      _ = _ := by rw [integral_const_mul,integral_const_mul]
  change (α^2/Real.pi)^d * (∫ z, ‖S z-h‖^2*w z) = _
  rw [hint]
  calc
    _ = (α^2/Real.pi)^d * (∫ z, (∑ j, ‖z j‖^2)*w z) +
        ‖h‖^2*((α^2/Real.pi)^d*(∫ z, w z)) - 2*((α^2/Real.pi)^d*(∫ z, R z)) := by ring
    _ = _ := by rw [h2.2,hm.2,h1.2]; ring

/-- The physical shifted field norm in the original inverse moving frame. -/
theorem coherentClassicalField_shifted_norm_eq
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) (h : OneBoson) :
    ‖coherentClassicalField b (y,z)-h‖^2 =
      ‖(∑ j, z j • b (Sum.inl j)) -
        (oneBosonModulation y).symm (physicalFourierUnitary (H := ℂ) h)‖^2 := by
  let F := physicalFourierUnitary (H := ℂ)
  let M := oneBosonModulation y
  let S := ∑ j, z j • b (Sum.inl j)
  have hF : F (coherentClassicalField b (y,z)) = M S := by
    simp only [F,coherentClassicalField,LinearIsometryEquiv.apply_symm_apply]
    simp only [M,S,map_sum,map_smul]
  have hM : M (S-M.symm (F h)) = M S-F h := by
    rw [map_sub,LinearIsometryEquiv.apply_symm_apply]
  calc
    _ = ‖F (coherentClassicalField b (y,z)-h)‖^2 :=
      congrArg (fun r : ℝ => r^2) (F.norm_map _).symm
    _ = ‖M (S-M.symm (F h))‖^2 := by rw [map_sub,hF,←hM]
    _ = _ := congrArg (fun r : ℝ => r^2) (M.norm_map _)

/-- The exact shifted moment of the same original localized coherent section. -/
theorem unshiftedLocalizedCoherentSection_shifted_field_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) (h : OneBoson) :
    let u := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    let V := inverseFrameLocalizedElectronNumberGraph b L U y
    let H := (oneBosonModulation y).symm (physicalFourierUnitary (H := ℂ) h)
    Integrable (fun z : Fin d → ℂ => ‖coherentClassicalField b (y,z)-h‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α u y z‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖coherentClassicalField b (y,z)-h‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α u y z‖^2) =
      (α^2)⁻¹ * ((∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume V‖^2) +
        (d:ℝ)*‖electronLocalization L y u‖^2) + ‖h‖^2*‖electronLocalization L y u‖^2 -
        2*α⁻¹ * (∑ j : Fin d, ⟪H,b (Sum.inl j)⟫_ℂ *
          ⟪(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V,
            (ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume V⟫_ℂ).re := by
  let u := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let V := inverseFrameLocalizedElectronNumberGraph b L U y
  let H := (oneBosonModulation y).symm (physicalFourierUnitary (H := ℂ) h)
  have he := inverseFrameLocalizedElectronNumberGraph_embedding b L U y
  have hcut : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V := by
    rw [he]
    exact inverseFrameLocalizedElectronState_cutoff b L N u hU y
  have hm := finiteModeCoherentEvaluation_electron_shifted_norm_moment b α hα N V hcut H
  have hn : ‖inverseFrameLocalizedElectronState b L u y‖ = ‖electronLocalization L y u‖ :=
    electron_compLp_unitary_norm (secondQuantization b (oneBosonModulation y)).symm _
  have hH : ‖H‖ = ‖h‖ := by
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  dsimp only at hm ⊢
  rw [he] at hm
  rw [hn,hH] at hm
  simpa only [coherentClassicalField_shifted_norm_eq,unshiftedLocalizedCoherentSection,H,V,u,he] using hm

end Spatial.Analysis

end
end

section

/-! Sharp complementary annihilation from the existing original number form.
Adjoin one orthogonal unit mode and apply the already proved modal positivity. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem orthogonal_unit_annihilation_sq_le {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (q : OneBoson)
    (hq : ‖q‖ = 1) (horth : ∀ j, ⟪q,b (Sum.inl j)⟫_ℂ = 0)
    (u : PhononNumberFormGraph) :
    ‖ordinaryAnnihilationHalfMap q u‖^2 ≤ finiteModeComplementNumberEnergy b u := by
  classical
  let v : Fin (d+1) → OneBoson := Fin.cons q (fun j => b (Sum.inl j))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [v,inner_self_eq_norm_sq_to_K,hq]
    · simp [v,horth]
      intro he
      have hz := congrArg Fin.val he
      change 0 = j.val + 1 at hz
      omega
    · have hz : ⟪b (Sum.inl i),q⟫_ℂ = 0 := inner_eq_zero_symm.1 (horth i)
      simpa [v] using hz
    · simpa [v] using (orthonormal_iff_ite.mp b.orthonormal (Sum.inl i) (Sum.inl j))
  obtain ⟨K,B,hB⟩ := exists_finiteLeft_physicalBasis v hv
  have h := finiteModeComplementNumberEnergy_nonneg B u
  unfold finiteModeComplementNumberEnergy at h ⊢
  simp_rw [hB] at h
  rw [Fin.sum_univ_succ] at h
  simp only [v,Fin.cons_zero,Fin.cons_succ] at h
  linarith

private theorem annihilationHalf_smul_kernel (c : ℂ) (f : OneBoson)
    (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap (c • f) u =
      starRingEnd ℂ c • ordinaryAnnihilationHalfMap f u := by
  simpa only [Fin.sum_univ_one] using
    ordinaryAnnihilationHalfMap_sum_modes (fun _ : Fin 1 => f) (fun _ => c) u

/-- The sharp original complementary-number bound for any orthogonal kernel. -/
theorem orthogonal_annihilation_sq_le {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (h : OneBoson)
    (horth : ∀ j, ⟪h,b (Sum.inl j)⟫_ℂ = 0)
    (u : PhononNumberFormGraph) :
    ‖ordinaryAnnihilationHalfMap h u‖^2 ≤ ‖h‖^2 * finiteModeComplementNumberEnergy b u := by
  by_cases hh : h = 0
  · subst h
    have hz := annihilationHalf_smul_kernel 0 (0 : OneBoson) u
    simp only [zero_smul,map_zero] at hz
    simp [hz]
  · have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
    let q : OneBoson := (‖h‖⁻¹ : ℂ) • h
    have hq : ‖q‖ = 1 := by
      simp [q,norm_smul,Complex.norm_real,hn]
    have ho : ∀ j, ⟪q,b (Sum.inl j)⟫_ℂ = 0 := by
      intro j
      simp [q,inner_smul_left,horth]
    have hb := orthogonal_unit_annihilation_sq_le b q hq ho u
    have he : h = (‖h‖ : ℂ) • q := by
      simp [q,smul_smul,hn]
    have ha : ‖ordinaryAnnihilationHalfMap h u‖^2 =
        ‖h‖^2 * ‖ordinaryAnnihilationHalfMap q u‖^2 := by
      conv_lhs => rw [he,annihilationHalf_smul_kernel]
      rw [norm_smul,mul_pow]
      simp only [RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg h)]
    rw [ha]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

/-- Cauchy--Schwarz in the original Fock space, with complementary number only. -/
theorem orthogonal_annihilation_pairing_le {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (h : OneBoson)
    (horth : ∀ j, ⟪h,b (Sum.inl j)⟫_ℂ = 0)
    (u : PhononNumberFormGraph) :
    |(⟪numberDomainEmbedding (1/2) (by norm_num) u,
      ordinaryAnnihilationHalfMap h u⟫_ℂ).re| ≤
      ‖numberDomainEmbedding (1/2) (by norm_num) u‖ * ‖h‖ *
        Real.sqrt (finiteModeComplementNumberEnergy b u) := by
  have hs := orthogonal_annihilation_sq_le b h horth u
  have hQ := finiteModeComplementNumberEnergy_nonneg b u
  have hn : ‖ordinaryAnnihilationHalfMap h u‖ ≤
      ‖h‖ * Real.sqrt (finiteModeComplementNumberEnergy b u) := by
    have he := Real.sq_sqrt hQ
    have hp : 0 ≤ ‖h‖ * Real.sqrt (finiteModeComplementNumberEnergy b u) :=
      mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (ordinaryAnnihilationHalfMap h u)]
  calc
    _ ≤ ‖⟪numberDomainEmbedding (1/2) (by norm_num) u,
      ordinaryAnnihilationHalfMap h u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖numberDomainEmbedding (1/2) (by norm_num) u‖ *
      ‖ordinaryAnnihilationHalfMap h u‖ := norm_inner_le_norm _ _
    _ ≤ _ := by nlinarith [norm_nonneg (numberDomainEmbedding (1/2) (by norm_num) u)]

/-- The same sharp bound after the original electron L² amplification. -/
theorem electron_orthogonal_annihilation_sq_le {d : ℕ} {J : Type*}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (h : OneBoson)
    (horth : ∀ j, ⟪h,b (Sum.inl j)⟫_ℂ = 0)
    (U : MeasureTheory.Lp PhononNumberFormGraph 2
      (MeasureTheory.volume : MeasureTheory.Measure Spatial.EuclideanSpace3)) :
    ‖(ordinaryAnnihilationHalfMap h).compLpL 2 MeasureTheory.volume U‖^2 ≤
      ‖h‖^2 * (‖numberHalfMap.compLpL 2 MeasureTheory.volume U‖^2 -
        ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2
          MeasureTheory.volume U‖^2) := by
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-start" *> out.flush)
  classical
  let μ : MeasureTheory.Measure Spatial.EuclideanSpace3 := MeasureTheory.volume
  let a := (ordinaryAnnihilationHalfMap h).compLpL 2 μ U
  let n := numberHalfMap.compLpL 2 μ U
  let v (j : Fin d) := (ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 μ U
  have hi (V : MeasureTheory.Lp BosonicFockSpace 2 μ) :
      MeasureTheory.Integrable (fun x => ‖V x‖^2) μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm
      (MeasureTheory.Lp.memLp V).aestronglyMeasurable).mp (MeasureTheory.Lp.memLp V)
  have hv : MeasureTheory.Integrable (fun x => ∑ j : Fin d, ‖v j x‖^2) μ :=
    MeasureTheory.integrable_finsetSum _ (fun j _ => hi (v j))
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-integrability" *> out.flush)
  have hp : ∀ᵐ x ∂μ, ‖a x‖^2 ≤ ‖h‖^2*(‖n x‖^2-∑ j : Fin d, ‖v j x‖^2) := by
    have hall : ∀ᵐ x ∂μ, ∀ j : Fin d, v j x = ordinaryAnnihilationHalfMap (b (Sum.inl j)) (U x) :=
      ae_all_iff.mpr (fun j => (ordinaryAnnihilationHalfMap (b (Sum.inl j))).coeFn_compLpL U)
    filter_upwards [(ordinaryAnnihilationHalfMap h).coeFn_compLpL U,
      numberHalfMap.coeFn_compLpL U,hall] with x ha hn hj
    simp only [a,n,v] at *
    rw [ha,hn]
    simp_rw [hj]
    exact orthogonal_annihilation_sq_le b h horth (U x)
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-pointwise" *> out.flush)
  have hb := MeasureTheory.integral_mono_ae (hi a) (((hi n).sub hv).const_mul (‖h‖^2)) hp
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-mono" *> out.flush)
  rw [MeasureTheory.integral_const_mul] at hb
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-const" *> out.flush)

  simp only [Pi.sub_apply] at hb
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-change" *> out.flush)
  rw [MeasureTheory.integral_sub (hi n) hv,
    MeasureTheory.integral_finsetSum _ (fun j _ => hi (v j))] at hb
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-integrals" *> out.flush)
  have hnorm (V : MeasureTheory.Lp BosonicFockSpace 2 μ) :
      (∫ x, ‖V x‖^2 ∂μ) = ‖V‖^2 := (l2_norm_sq (𝕜 := ℂ) V).symm
  simp only [hnorm] at hb
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-norms" *> out.flush)
  exact hb
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "complement-done" *> out.flush)

end Spatial.Analysis

end
end
