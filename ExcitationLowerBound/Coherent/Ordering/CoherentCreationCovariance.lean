import ExcitationLowerBound.Coherent.Measure.CoherentJointResolutions
import ExcitationLowerBound.Coherent.Ordering.FiniteParticleFieldAlgebra
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality

/-!
# Coherent Creation Covariance
-/

section

/-! Creation covariance for the actual coherent evaluation, with the original
occupation normalization and original maximal creator graph. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

private theorem gaussianOccupationAmplitude_raise (n : ℕ) (z : ℂ) :
    (Real.sqrt (n+1:ℕ):ℂ) * gaussianOccupationAmplitude (n+1) z =
      (starRingEnd ℂ z) * gaussianOccupationAmplitude n z := by
  have hf : Real.sqrt (n.factorial:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hn : Real.sqrt (n+1:ℕ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hs : Real.sqrt ((n+1).factorial:ℝ) =
      Real.sqrt (n+1:ℕ)*Real.sqrt (n.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  unfold gaussianOccupationAmplitude
  rw [hs,Complex.ofReal_mul,pow_succ]
  have hfc : (Real.sqrt (n.factorial:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hnc : (Real.sqrt (n+1:ℕ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  field_simp
  ring

theorem finiteGaussianOccupationAmplitude_raise {d : ℕ} (p : Fin d → ℕ)
    (j : Fin d) (w : Fin d → ℂ) :
    (Real.sqrt (p j+1:ℕ):ℂ) *
      finiteGaussianOccupationAmplitude (Function.update p j (p j+1)) w =
        (starRingEnd ℂ (w j)) * finiteGaussianOccupationAmplitude p w := by
  classical
  unfold finiteGaussianOccupationAmplitude
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have he : (∏ l ∈ Finset.univ.erase j,
      gaussianOccupationAmplitude (Function.update p j (p j+1) l) (w l)) =
      ∏ l ∈ Finset.univ.erase j, gaussianOccupationAmplitude (p l) (w l) := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [he,←mul_assoc,gaussianOccupationAmplitude_raise,mul_assoc]

/-- Covariance on each actual finite-mode block basis vector, with the
creator domain derived from the original occupation graph theorem. -/
theorem finiteModeCoherentEvaluation_creation_basis {J : Type*} {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (p : Fin d → ℕ)
    (q : J →₀ ℕ) (j : Fin d) (z : Fin d → ℂ) :
    ∃ hu : finiteModeBlockFamily b p q ∈ (ordinaryCreation (b (Sum.inl j))).domain,
      finiteModeCoherentEvaluation b α
        (ordinaryCreation (b (Sum.inl j)) ⟨finiteModeBlockFamily b p q,hu⟩) z =
          ((α:ℂ)*starRingEnd ℂ (z j)) • finiteModeCoherentEvaluation b α (finiteModeBlockFamily b p q) z := by
  classical
  obtain ⟨hu,hc⟩ := finiteModeFockFactorization_creation_coordinates b p q j
  refine ⟨hu,?_⟩
  rw [finiteModeCoherentEvaluation_basis]
  change coherentOccupationEvaluationCLM (α • z)
    (finiteModeFockFactorization b (ordinaryCreation (b (Sum.inl j)) ⟨finiteModeBlockFamily b p q,hu⟩)) = _
  rw [hc,map_smul]
  change (Real.sqrt (p j+1:ℕ):ℂ) •
    coherentOccupationEvaluation (α • z) (lp.single 2 (Function.update p j (p j+1))
      ((complementOccupationCoordinates b).symm (lp.single 2 q 1))) = _
  rw [coherentOccupationEvaluation_single,smul_smul,
    finiteGaussianOccupationAmplitude_raise,
    smul_smul]
  simp only [Pi.smul_apply,RCLike.real_smul_eq_coe_mul,map_mul,RCLike.conj_ofReal,mul_assoc]
  rfl

/-- Exact creation covariance on the original complete number-form graph.
The graph dense-span extension adds no domain or moment hypothesis. -/
theorem finiteModeCoherentEvaluation_creation_graph {J : Type*} {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (j : Fin d) (z : Fin d → ℂ) :
    (finiteModeCoherentEvaluationCLM b α z).comp (ordinaryCreationHalfMap (b (Sum.inl j))) =
      ((α:ℂ)*starRingEnd ℂ (z j)) •
        (finiteModeCoherentEvaluationCLM b α z).comp (numberDomainEmbedding (1/2) (by norm_num)) := by
  apply ContinuousLinearMap.ext_on (occupationNumberGraph_span_dense b)
  rintro v ⟨m,rfl⟩
  obtain ⟨⟨p,q⟩,hm⟩ := (finiteModeOccupationEquiv d J).symm.surjective m
  rw [←hm]
  obtain ⟨hu,hc⟩ := finiteModeCoherentEvaluation_creation_basis b α p q j z
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (occupationNumberGraphVector b ((finiteModeOccupationEquiv d J).symm (p,q))) = finiteModeBlockFamily b p q := by
    rw [numberDomainEmbedding_apply]
    rfl
  have hv : ordinaryCreationHalfMap (b (Sum.inl j))
      (occupationNumberGraphVector b ((finiteModeOccupationEquiv d J).symm (p,q))) =
      ordinaryCreation (b (Sum.inl j)) ⟨finiteModeBlockFamily b p q,hu⟩ := by
    rw [ordinaryCreationHalfMap_apply]
    apply (ordinaryCreation (b (Sum.inl j))).mem_graph_snd_inj
      ((ordinaryCreation (b (Sum.inl j))).mem_graph _)
      ((ordinaryCreation (b (Sum.inl j))).mem_graph _)
    exact he
  simp only [ContinuousLinearMap.comp_apply,smul_apply,he,hv]
  exact hc

/-- Creation covariance on the invariant original finite-particle domain. -/
theorem finiteParticleCreation_coherentEvaluation {J : Type*} {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (j : Fin d)
    (z : Fin d → ℂ) (u : finiteSectorDomain Sector) :
    finiteModeCoherentEvaluation b α (finiteParticleCreation (b (Sum.inl j)) u).val z =
      ((α:ℂ)*starRingEnd ℂ (z j)) • finiteModeCoherentEvaluation b α u.val z := by
  let U : PhononNumberFormGraph :=
    ⟨u.val,finiteSectorDomain_le Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ)) u.property⟩
  have he : numberDomainEmbedding (1/2) (by norm_num) U = u.val := by
    rw [numberDomainEmbedding_apply]
    rfl
  have hv : ordinaryCreationHalfMap (b (Sum.inl j)) U = (finiteParticleCreation (b (Sum.inl j)) u).val := by
    rw [ordinaryCreationHalfMap_apply]
    apply (ordinaryCreation (b (Sum.inl j))).mem_graph_snd_inj
      ((ordinaryCreation (b (Sum.inl j))).mem_graph _)
      (finiteParticleCreation_graph (b (Sum.inl j)) u)
    exact he
  have h := congrArg (fun T : PhononNumberFormGraph →L[ℂ] complementOccupationFock b => T U)
    (finiteModeCoherentEvaluation_creation_graph b α j z)
  simpa only [ContinuousLinearMap.comp_apply,smul_apply,he,hv,finiteModeCoherentEvaluationCLM_apply] using h

/-- Every finite creator word has its exact coherent monomial, including
repeated indices, on the original finite-particle vectors. -/
theorem finiteParticleCreationWord_coherentEvaluation {J : Type*} {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ)
    (js : List (Fin d)) (z : Fin d → ℂ) (u : finiteSectorDomain Sector) :
    finiteModeCoherentEvaluation b α
      (finiteParticleCreationWord (js.map (fun j => b (Sum.inl j))) u).val z =
        (js.map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod • finiteModeCoherentEvaluation b α u.val z := by
  induction js with
  | nil => simp [finiteParticleCreationWord]
  | cons j js ih =>
    change finiteModeCoherentEvaluation b α
      (finiteParticleCreation (b (Sum.inl j))
        (finiteParticleCreationWord (js.map (fun j => b (Sum.inl j))) u)).val z =
          (((α:ℂ)*starRingEnd ℂ (z j)) * (js.map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod) •
            finiteModeCoherentEvaluation b α u.val z
    rw [finiteParticleCreation_coherentEvaluation,ih,smul_smul]

section InnerResolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Mixed coherent resolution derived from the existing original resolution
isometry. This includes integrability and the literal pi normalization. -/
theorem coherentOccupationEvaluation_inner_resolution {d : ℕ}
    (u v : lp (fun _ : Fin d → ℕ => E) 2) :
    Integrable (fun w : Fin d → ℂ => ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ) ∧
    (Real.pi^d:ℂ)⁻¹ * (∫ w : Fin d → ℂ,
      ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ) = ⟪u,v⟫_ℂ := by
  let f := (coherentOccupationEvaluation_memLp u).toLp (fun w => coherentOccupationEvaluation w u)
  let g := (coherentOccupationEvaluation_memLp v).toLp (fun w => coherentOccupationEvaluation w v)
  have he : (fun w : Fin d → ℂ => ⟪f w,g w⟫_ℂ) =ᵐ[volume]
      (fun w => ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ) := by
    filter_upwards [(coherentOccupationEvaluation_memLp u).coeFn_toLp,
      (coherentOccupationEvaluation_memLp v).coeFn_toLp] with w hu hv
    rw [show f w = coherentOccupationEvaluation w u from hu,
      show g w = coherentOccupationEvaluation w v from hv]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) f g).congr he,?_⟩
  let c : ℝ := (Real.sqrt (Real.pi^d))⁻¹
  have hu := coherentResolutionIsometry_ae u
  have hv := coherentResolutionIsometry_ae v
  change (coherentResolutionIsometry u : (Fin d → ℂ) → E) =ᵐ[volume]
    (fun w => (c:ℂ) • coherentOccupationEvaluation w u) at hu
  change (coherentResolutionIsometry v : (Fin d → ℂ) → E) =ᵐ[volume]
    (fun w => (c:ℂ) • coherentOccupationEvaluation w v) at hv
  have hc : (c:ℂ)^2 = (Real.pi^d:ℂ)⁻¹ := by
    have hr : c^2 = (Real.pi^d)⁻¹ := by
      dsimp only [c]
      rw [inv_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast hr
  have hinner := coherentResolutionIsometry.inner_map_map u v
  rw [L2.inner_def] at hinner
  calc
    _ = ∫ w : Fin d → ℂ, (c:ℂ)^2 *
        ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ := by
      rw [integral_const_mul,hc]
    _ = ∫ w : Fin d → ℂ, ⟪coherentResolutionIsometry u w,coherentResolutionIsometry v w⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [hu,hv] with w hu hv
      rw [hu,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
      ring
    _ = _ := hinner

/-- Alpha-scaled mixed coherent resolution, preserving the real dimension 2d
of the actual complex product volume and inner products linear in slot two. -/
theorem coherentOccupationEvaluation_inner_resolution_scaled {d : ℕ}
    (α : ℝ) (hα : 0 < α) (u v : lp (fun _ : Fin d → ℕ => E) 2) :
    Integrable (fun z : Fin d → ℂ =>
      ⟪coherentOccupationEvaluation (α • z) u,coherentOccupationEvaluation (α • z) v⟫_ℂ) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ,
      ⟪coherentOccupationEvaluation (α • z) u,coherentOccupationEvaluation (α • z) v⟫_ℂ) = ⟪u,v⟫_ℂ := by
  let f := fun w : Fin d → ℂ => ⟪coherentOccupationEvaluation w u,coherentOccupationEvaluation w v⟫_ℂ
  have h := coherentOccupationEvaluation_inner_resolution u v
  refine ⟨(integrable_comp_smul_iff volume f hα.ne').mpr h.1,?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hi := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,RCLike.real_smul_eq_coe_mul] at hi
  change ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, f (α • z)) = _
  rw [hi]
  have hsreal : (α^2/Real.pi)^d*(α^(2*d))⁻¹ = (Real.pi^d)⁻¹ := by
    rw [div_pow,pow_mul]
    field_simp [hα.ne',Real.pi_ne_zero]

  have hs : ((α^2/Real.pi)^d:ℂ) * (RCLike.ofReal ((α^(2*d))⁻¹):ℂ) =
      (Real.pi^d:ℂ)⁻¹ := by
    have hcast := congrArg Complex.ofReal hsreal
    simpa only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_div,Complex.ofReal_inv] using hcast
  rw [←mul_assoc,hs]
  exact h.2

end InnerResolution

/-- Mixed coherent resolution on the original Fock space and its actual
complementary occupation carrier. -/
theorem finiteModeCoherentEvaluation_inner_resolution {J : Type*} {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α)
    (u v : BosonicFockSpace) :
    Integrable (fun z : Fin d → ℂ => ⟪finiteModeCoherentEvaluation b α u z,finiteModeCoherentEvaluation b α v z⟫_ℂ) ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ,
      ⟪finiteModeCoherentEvaluation b α u z,finiteModeCoherentEvaluation b α v z⟫_ℂ) = ⟪u,v⟫_ℂ := by
  simpa only [finiteModeCoherentEvaluation,LinearIsometryEquiv.inner_map_map] using
    coherentOccupationEvaluation_inner_resolution_scaled α hα
      (finiteModeFockFactorization b u) (finiteModeFockFactorization b v)

/-- Exact graph adjointness iterated along a creator word, with the source
reversed annihilator order and the original finite-particle vectors. -/
theorem finiteParticleCreationWord_pairing (fs : List OneBoson)
    (u v : finiteSectorDomain Sector) :
    ⟪(finiteParticleCreationWord fs u).val,v.val⟫_ℂ =
      ⟪u.val,(finiteParticleAnnihilationWord fs v).val⟫_ℂ := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    change ⟪(finiteParticleCreation f (finiteParticleCreationWord fs u)).val,v.val⟫_ℂ =
      ⟪u.val,(finiteParticleAnnihilationWord fs (finiteParticleAnnihilation f v)).val⟫_ℂ
    calc
      _ = ⟪(finiteParticleCreationWord fs u).val,(finiteParticleAnnihilation f v).val⟫_ℂ :=
        ccr_graph_pair_creation f _ _ _ _
          (finiteParticleCreation_graph f (finiteParticleCreationWord fs u)) (finiteParticleAnnihilation_graph f v)
      _ = _ := ih _

/-- The exact coherent monomial moment is the full native CCR contraction
expansion. Every positional term is present; no grouped trace identity is
assumed. Alpha factors are explicit in the creator monomials. -/
theorem finiteParticle_coherent_antinormal_moment {J : Type*} {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α)
    (is js : List (Fin d)) (u : finiteSectorDomain Sector) :
    let F := fun z : Fin d → ℂ =>
      starRingEnd ℂ ((is.map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod) *
        (js.map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod *
          (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
    Integrable F ∧ ((α^2/Real.pi)^d:ℂ)*(∫ z, F z) =
      ⟪u.val,(finiteParticleNormalOrdering (is.map (fun j => b (Sum.inl j)))
        (js.map (fun j => b (Sum.inl j))) u).val⟫_ℂ := by
  let cu := finiteParticleCreationWord (is.map (fun j => b (Sum.inl j))) u
  let cv := finiteParticleCreationWord (js.map (fun j => b (Sum.inl j))) u
  have h := finiteModeCoherentEvaluation_inner_resolution b α hα cu.val cv.val
  have he (z : Fin d → ℂ) :
      ⟪finiteModeCoherentEvaluation b α cu.val z,finiteModeCoherentEvaluation b α cv.val z⟫_ℂ =
      starRingEnd ℂ ((is.map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod) *
        (js.map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod *
          (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ) := by
    rw [show cu = finiteParticleCreationWord (is.map (fun j => b (Sum.inl j))) u from rfl,
      show cv = finiteParticleCreationWord (js.map (fun j => b (Sum.inl j))) u from rfl,
      finiteParticleCreationWord_coherentEvaluation,finiteParticleCreationWord_coherentEvaluation,
      inner_smul_left,inner_smul_right]
    have hs : ⟪finiteModeCoherentEvaluation b α u.val z,finiteModeCoherentEvaluation b α u.val z⟫_ℂ =
        (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow] using
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (finiteModeCoherentEvaluation b α u.val z)
    rw [hs]
    ring
  simp_rw [he] at h
  refine ⟨h.1,h.2.trans ?_⟩
  rw [finiteParticleCreationWord_pairing]
  have hn := congrArg (fun T : Module.End ℂ (finiteSectorDomain Sector) => T u)
    (finiteParticle_normal_ordering (is.map (fun j => b (Sum.inl j))) (js.map (fun j => b (Sum.inl j))))
  exact congrArg (fun w : finiteSectorDomain Sector => ⟪u.val,w.val⟫_ℂ) hn

end Spatial.Analysis

end
end
