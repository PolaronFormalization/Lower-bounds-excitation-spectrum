import ExcitationLowerBound.Coherent.Ordering.CoherentComplementAnnihilation
import ExcitationLowerBound.Coherent.Ordering.ConstantWeylNumberEnergy
import StrongCoupling.Spatial.Basic

/-!
# Coherent Displaced Number Comparison
-/

section

/-! Complementary kernels for the same-law displaced-number comparison.
All annihilators and number forms are the existing original operators. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The literal finite orthogonal sum leaves an orthogonal kernel. -/
theorem finiteModeKernelComplement_orthogonal
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (h : OneBoson) (j : Fin d) :
    ⟪h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i),b (Sum.inl j)⟫_ℂ = 0 := by
  classical
  have hv := b.orthonormal.comp (fun i : Fin d => Sum.inl i) Sum.inl_injective
  have hp : ⟪∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i),b (Sum.inl j)⟫_ℂ =
      starRingEnd ℂ ⟪b (Sum.inl j),h⟫_ℂ :=
    hv.inner_left_fintype (fun i => ⟪b (Sum.inl i),h⟫_ℂ) j
  rw [inner_sub_left,hp,inner_conj_symm]
  exact sub_self _

/-- The complementary kernel has at most the norm of the original test field. -/
theorem finiteModeKernelComplement_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (h : OneBoson) :
    ‖h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)‖ ≤ ‖h‖ := by
  classical
  let P := ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)
  let q := h-P
  have ho : ⟪q,P⟫_ℂ = 0 := by
    dsimp only [P]
    rw [inner_sum]
    simp only [inner_smul_right]
    have hj (j : Fin d) : ⟪q,b (Sum.inl j)⟫_ℂ = 0 :=
      finiteModeKernelComplement_orthogonal b h j
    simp only [hj,mul_zero,Finset.sum_const_zero]
  have he : q+P = h := sub_add_cancel h P
  have hn := norm_add_sq (𝕜 := ℂ) q P
  rw [he,ho] at hn
  simp only [map_zero,mul_zero,add_zero] at hn
  change ‖q‖ ≤ ‖h‖
  nlinarith [sq_nonneg ‖P‖,norm_nonneg q,norm_nonneg h]

/-- Split the original annihilator into complementary and retained modal parts. -/
theorem finiteModeKernelComplement_annihilation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (h : OneBoson)
    (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap h u =
      ordinaryAnnihilationHalfMap
        (h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)) u +
      ∑ i : Fin d, ⟪h,b (Sum.inl i)⟫_ℂ • ordinaryAnnihilationHalfMap (b (Sum.inl i)) u := by
  classical
  let q := h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)
  let v : Fin (d+1) → OneBoson := Fin.cons q (fun i => b (Sum.inl i))
  let c : Fin (d+1) → ℂ := Fin.cons 1 (fun i => ⟪b (Sum.inl i),h⟫_ℂ)
  have hk : (∑ i : Fin (d+1), c i • v i) = h := by
    rw [Fin.sum_univ_succ]
    simp only [v,c,Fin.cons_zero,Fin.cons_succ,one_smul]
    exact sub_add_cancel h _
  have he := ordinaryAnnihilationHalfMap_sum_modes v c u
  rw [hk,Fin.sum_univ_succ] at he
  simpa only [v,c,Fin.cons_zero,Fin.cons_succ,map_one,one_smul,inner_conj_symm] using he

/-- The complementary cross term on the actual cutoff electron state. -/
theorem finiteModeKernelComplement_electron_pairing_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (h : OneBoson) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    let q := h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)
    let Q := ‖numberHalfMap.compLpL 2 volume U‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2
    |(⟪Y,(ordinaryAnnihilationHalfMap q).compLpL 2 volume U⟫_ℂ).re| ≤
      ‖Y‖*‖h‖*Real.sqrt Q := by
  classical
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let q := h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)
  let Q := ‖numberHalfMap.compLpL 2 volume U‖^2 -
    ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2
  let A := (ordinaryAnnihilationHalfMap q).compLpL 2 volume U
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    rw [finiteModeElectronComplementNumberEnergy_eq_finite b N U hU]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : ‖A‖^2 ≤ ‖q‖^2*Q :=
    electron_orthogonal_annihilation_sq_le b q (finiteModeKernelComplement_orthogonal b h) U
  have hq : ‖q‖ ≤ ‖h‖ := finiteModeKernelComplement_norm_le b h
  have hsq : ‖q‖^2 ≤ ‖h‖^2 := by nlinarith [norm_nonneg q,norm_nonneg h]
  have hs' : ‖A‖^2 ≤ ‖h‖^2*Q :=
    hs.trans (mul_le_mul_of_nonneg_right hsq hQ)
  have ha : ‖A‖ ≤ ‖h‖*Real.sqrt Q := by
    have hrt := Real.sq_sqrt hQ
    have hp : 0 ≤ ‖h‖*Real.sqrt Q := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg A]
  change |(⟪Y,A⟫_ℂ).re| ≤ ‖Y‖*‖h‖*Real.sqrt Q
  calc
    _ ≤ ‖⟪Y,A⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Y‖*‖A‖ := norm_inner_le_norm _ _
    _ ≤ _ := by nlinarith [norm_nonneg Y]

private theorem finite_sum_compLpL_apply {m : ℕ}
    (L : Fin m → PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (∑ j : Fin m, L j).compLpL 2 volume U = ∑ j : Fin m, (L j).compLpL 2 volume U := by
  classical
  have hz : (0 : PhononNumberFormGraph →L[ℂ] BosonicFockSpace).compLpL 2
      (volume : Measure Spatial.EuclideanSpace3) = 0 := by
    apply ContinuousLinearMap.ext
    intro V
    apply Lp.ext
    filter_upwards [(0 : PhononNumberFormGraph →L[ℂ] BosonicFockSpace).coeFn_compLpL V,
      Lp.coeFn_zero (BosonicFockSpace) 2 (volume : Measure Spatial.EuclideanSpace3)] with x hx hz
    simpa only [zero_apply] using hx.trans hz.symm
  have hs (s : Finset (Fin m)) : (∑ j ∈ s, L j).compLpL 2 volume U =
      ∑ j ∈ s, (L j).compLpL 2 volume U := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,hz,zero_apply]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,ContinuousLinearMap.add_compLpL,
        add_apply,ih,Finset.sum_insert hj]
  exact hs Finset.univ

/-- Exact complementary/retained split after the original L² amplification. -/
theorem finiteModeKernelComplement_electron_annihilation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (h : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (ordinaryAnnihilationHalfMap h).compLpL 2 volume U =
      (ordinaryAnnihilationHalfMap
        (h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i))).compLpL 2 volume U +
      ∑ i : Fin d, ⟪h,b (Sum.inl i)⟫_ℂ •
        (ordinaryAnnihilationHalfMap (b (Sum.inl i))).compLpL 2 volume U := by
  classical
  have he : ordinaryAnnihilationHalfMap h =
      ordinaryAnnihilationHalfMap
        (h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)) +
      ∑ i : Fin d, ⟪h,b (Sum.inl i)⟫_ℂ • ordinaryAnnihilationHalfMap (b (Sum.inl i)) := by
    apply ContinuousLinearMap.ext
    intro u
    simpa only [add_apply,sum_apply,
      smul_apply] using finiteModeKernelComplement_annihilation b h u
  rw [he,ContinuousLinearMap.add_compLpL,add_apply,finite_sum_compLpL_apply]
  simp only [ContinuousLinearMap.smul_compLpL,smul_apply]

private theorem annihilationHalfMap_real_smul (r : ℝ) (h : OneBoson) :
    ordinaryAnnihilationHalfMap ((r:ℂ) • h) = (r:ℂ) • ordinaryAnnihilationHalfMap h := by
  apply ContinuousLinearMap.ext
  intro u
  have hr : starRingEnd ℂ (r:ℂ) = (r:ℂ) := Complex.conj_ofReal r
  simpa only [Fin.sum_univ_one,smul_apply,hr] using
    ordinaryAnnihilationHalfMap_sum_modes (fun _ : Fin 1 => h) (fun _ => (r:ℂ)) u

/-- Exact shifted number form on the original electron number graph. -/
theorem electronNumberGraph_scaled_displacement_energy (α : ℝ) (h : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) ((-α:ℂ) • h)).compLpL 2 volume U)‖^2 =
      ‖numberHalfMap.compLpL 2 volume U‖^2 -
      2*α*(⟪(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U,
        (ordinaryAnnihilationHalfMap h).compLpL 2 volume U⟫_ℂ).re +
      α^2*‖h‖^2*‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 := by
  have he := electronNumberGraph_weyl_energy ((-α:ℂ) • h) U
  rw [show (-α:ℂ) = ((-α:ℝ):ℂ) from rfl,annihilationHalfMap_real_smul,
    ContinuousLinearMap.smul_compLpL,smul_apply,inner_smul_right] at he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq] at he
  calc
    _ = _ := he
    _ = _ := by ring

private theorem displaced_difference_algebra (α n s m H a q t D : ℝ)
    (hα : α ≠ 0) (ha : a = q+t) :
    (α^2)⁻¹*(n-2*α*a+α^2*H*m) -
      ((α^2)⁻¹*(s+D*m)+H*m-2*α⁻¹*t) =
    (α^2)⁻¹*(n-s)-D*(α^2)⁻¹*m-2*α⁻¹*q := by
  rw [ha]
  field_simp [hα]
  ring

/-- Exact complementary-number difference before taking absolute values. -/
theorem finiteModeCoherentEvaluation_displaced_number_difference
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (h : OneBoson) :
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    let q := h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)
    let Q := ‖numberHalfMap.compLpL 2 volume U‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2
    (α^2)⁻¹ * ‖numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) ((-α:ℂ) • h)).compLpL 2 volume U)‖^2 -
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖(∑ j, z j • b (Sum.inl j))-h‖^2 *
        ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2) =
    (α^2)⁻¹*Q - (d:ℝ)*(α^2)⁻¹*‖Y‖^2 - 2*α⁻¹ *
      (⟪Y,(ordinaryAnnihilationHalfMap q).compLpL 2 volume U⟫_ℂ).re := by
  classical
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let q := h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)
  have hw := electronNumberGraph_scaled_displacement_energy α h U
  have hm := finiteModeCoherentEvaluation_electron_shifted_norm_moment b α hα N U hU h
  have ha := finiteModeKernelComplement_electron_annihilation b h U
  have hc : (⟪Y,(ordinaryAnnihilationHalfMap h).compLpL 2 volume U⟫_ℂ).re =
      (⟪Y,(ordinaryAnnihilationHalfMap q).compLpL 2 volume U⟫_ℂ).re +
      (∑ j : Fin d, ⟪h,b (Sum.inl j)⟫_ℂ *
        ⟪Y,(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U⟫_ℂ).re := by
    rw [ha,inner_add_right,inner_sum]
    simp only [inner_smul_right,Complex.add_re,q]
  dsimp only at hm ⊢
  rw [hw,hm.2]
  exact displaced_difference_algebra α _ _ _ _ _ _ _ (d:ℝ) hα.ne' hc

/-- Native Weyl/Γ covariance on the original complete number graph. -/
theorem secondQuantizationNumberGraph_weyl {K : Type*}
    (b : HilbertBasis K ℂ OneBoson) (T : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (f : OneBoson) (u : PhononNumberFormGraph) :
    secondQuantizationNumberGraph b T
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u) =
    weylWeightedMap (1/2) (by norm_num) (by norm_num) (T f)
      (secondQuantizationNumberGraph b T u) := by
  apply numberDomainEmbedding_injective (1/2) (by norm_num)
  have hW (g : OneBoson) (v : PhononNumberFormGraph) :
      numberDomainEmbedding (1/2) (by norm_num)
        (weylWeightedMap (1/2) (by norm_num) (by norm_num) g v) =
      weylUnitary g (numberDomainEmbedding (1/2) (by norm_num) v) :=
    weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) g v
  rw [secondQuantizationNumberGraph_embedding,hW,hW,secondQuantizationNumberGraph_embedding]
  exact secondQuantization_weyl b T f _

/-- Number energy of the original complete graph is invariant under Γ(T). -/
theorem secondQuantizationNumberGraph_number_energy {K : Type*}
    (b : HilbertBasis K ℂ OneBoson) (T : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (u : PhononNumberFormGraph) :
    ‖numberHalfMap (secondQuantizationNumberGraph b T u)‖^2 = ‖numberHalfMap u‖^2 := by
  have hg := phononNumberFormGraph_norm_energy (secondQuantizationNumberGraph b T u)
  have hu := phononNumberFormGraph_norm_energy u
  rw [LinearIsometryEquiv.norm_map,secondQuantizationNumberGraph_embedding,
    LinearIsometryEquiv.norm_map] at hg
  linarith

/-- Inverse moving frames carry exactly the inverse one-phonon parameter. -/
theorem inverse_secondQuantizationNumberGraph_weyl {K : Type*}
    (b : HilbertBasis K ℂ OneBoson) (T : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (f : OneBoson) (u : PhononNumberFormGraph) :
    weylWeightedMap (1/2) (by norm_num) (by norm_num) (T.symm f)
      ((secondQuantizationNumberGraph b T).symm u) =
    (secondQuantizationNumberGraph b T).symm
      (weylWeightedMap (1/2) (by norm_num) (by norm_num) f u) := by
  apply (secondQuantizationNumberGraph b T).injective
  rw [secondQuantizationNumberGraph_weyl,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

/-- The inverse Γ graph map preserves the same original number energy. -/
theorem inverse_secondQuantizationNumberGraph_number_energy {K : Type*}
    (b : HilbertBasis K ℂ OneBoson) (T : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (u : PhononNumberFormGraph) :
    ‖numberHalfMap ((secondQuantizationNumberGraph b T).symm u)‖^2 = ‖numberHalfMap u‖^2 := by
  have h := secondQuantizationNumberGraph_number_energy b T ((secondQuantizationNumberGraph b T).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

private theorem displaced_difference_abs_bound (α Q D M B X : ℝ)
    (hα : 0 < α) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hX : |X| ≤ M*B*Real.sqrt Q) :
    |(α^2)⁻¹*Q-D*(α^2)⁻¹*M^2-2*α⁻¹*X| ≤
      (α^2)⁻¹*Q+2*B*M*Real.sqrt ((α^2)⁻¹*Q)+D*(α^2)⁻¹*M^2 := by
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "displaced-abs-start" *> out.flush)
  have hroot : Real.sqrt ((α^2)⁻¹*Q) = α⁻¹*Real.sqrt Q := by
    rw [Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg α)),Real.sqrt_inv,
      Real.sqrt_sq_eq_abs,abs_of_pos hα]
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "displaced-abs-root" *> out.flush)
  have ht : 0 ≤ (α^2)⁻¹*Q := mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hQ
  have hd : 0 ≤ D*(α^2)⁻¹*M^2 := by positivity
  have hcross : |2*α⁻¹*X| ≤ 2*B*M*Real.sqrt ((α^2)⁻¹*Q) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*α⁻¹),hroot]
    calc
      _ ≤ (2*α⁻¹)*(M*B*Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "displaced-abs-cross" *> out.flush)
  have hc := abs_le.mp hcross
  apply abs_le.mpr
  constructor
  · linarith only [hc.2,ht,hd]
  · linarith only [hc.1,ht,hd]

/-- The pointwise displaced-number estimate on the original state. -/
theorem finiteModeCoherentEvaluation_displaced_number_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (h : OneBoson) :
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    let Q := ‖numberHalfMap.compLpL 2 volume U‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2
    |(α^2)⁻¹ * ‖numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) ((-α:ℂ) • h)).compLpL 2 volume U)‖^2 -
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖(∑ j, z j • b (Sum.inl j))-h‖^2 *
        ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2)| ≤
    (α^2)⁻¹*Q + 2*‖h‖*‖Y‖*Real.sqrt ((α^2)⁻¹*Q) + (d:ℝ)*(α^2)⁻¹*‖Y‖^2 := by
  classical
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let q := h - ∑ i : Fin d, ⟪b (Sum.inl i),h⟫_ℂ • b (Sum.inl i)
  let Q := ‖numberHalfMap.compLpL 2 volume U‖^2 -
    ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    rw [finiteModeElectronComplementNumberEnergy_eq_finite b N U hU]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp := finiteModeKernelComplement_electron_pairing_le b h N U hU
  have hd := finiteModeCoherentEvaluation_displaced_number_difference b α hα N U hU h
  dsimp only at hd ⊢
  rw [hd]
  exact displaced_difference_abs_bound α Q (d:ℝ) ‖Y‖ ‖h‖
    (⟪Y,(ordinaryAnnihilationHalfMap q).compLpL 2 volume U⟫_ℂ).re
    hα hQ (Nat.cast_nonneg d) (norm_nonneg Y) (norm_nonneg h) hp

end Spatial.Analysis

end
end
