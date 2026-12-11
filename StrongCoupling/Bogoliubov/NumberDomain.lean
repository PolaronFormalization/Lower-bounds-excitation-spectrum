module

public import StrongCoupling.Bogoliubov.SqueezingLimit
public import StrongCoupling.Bogoliubov.FiniteDiagonal
public import StrongCoupling.Analysis.Compactness.WeakMaps

/-!
# Squeezing preserves the number form domain

The finite-mode graph estimates have a common bound controlled by the
trace of K on the internal modes and the lowest internal frequency. Bounded sequences in
graph coordinates have weakly convergent subsequences. Strong convergence
in Fock space identifies their images under the number embedding. Applying
this argument in both directions gives a continuous linear equivalence on
the graph of the square root of the number operator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Fock Filter StrongCoupling.Pekar
open scoped Topology InnerProductSpace

namespace StrongCoupling.Bogoliubov

/-- Common graph norm bound for squeezing and its inverse at every cutoff. -/
def squeezingGraphBound : ℝ :=
  Real.sqrt (Real.exp (quadraticTrace / internalModeFrequency 0))

private theorem frequency_factor_le (n : ℕ) :
    max 1 (max (internalModeFrequency n) (internalModeFrequency n)⁻¹) ≤
      Real.exp (internalResponseEigenvalue n / internalModeFrequency 0) := by
  have hn := internalModeFrequency_pos n
  have h₀ := internalModeFrequency_pos 0
  have hk := internalResponseEigenvalue_pos n
  have hone : 1 ≤ Real.exp (internalResponseEigenvalue n / internalModeFrequency 0) :=
    Real.one_le_exp (by positivity)
  refine max_le hone (max_le ((internalModeFrequency_lt_one n).le.trans hone) ?_)
  calc
    _ = (1 - internalModeFrequency n) / internalModeFrequency n + 1 := by
      field_simp
      ring
    _ ≤ internalResponseEigenvalue n / internalModeFrequency 0 + 1 := by
      refine add_le_add_left (div_le_div₀ hk.le (internalModeFrequency_defect_bound n).2 h₀ ?_) _
      exact internalModeFrequency_monotone (Nat.zero_le n)
    _ ≤ _ := Real.add_one_le_exp _

/-- The finite product in the graph estimate remains bounded as modes are added. -/
theorem finiteSqueezing_product_le (M : ℕ) :
    (∏ i : Fin M, max 1 (max (Real.sqrt (1 - finiteModeCoupling M i))
      (Real.sqrt (1 - finiteModeCoupling M i))⁻¹)) ≤ squeezingGraphBound ^ 2 := by
  rw [squeezingGraphBound, Real.sq_sqrt (Real.exp_pos _).le]
  calc
    _ ≤ ∏ i : Fin M, Real.exp (internalResponseEigenvalue i.val / internalModeFrequency 0) :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans (le_max_left _ _))
        (fun i _ => frequency_factor_le i.val)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_range internalResponseEigenvalue]
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (internalResponseEigenvalue_summable.sum_le_tsum _ (fun n _ =>
          (internalResponseEigenvalue_pos n).le)) (internalModeFrequency_pos 0).le

private theorem graph_norm_bound (M : ℕ) (u v : Space)
    (h : ‖v‖ ^ 2 ≤ (∏ i : Fin M, max 1 (max (Real.sqrt (1 - finiteModeCoupling M i))
      (Real.sqrt (1 - finiteModeCoupling M i))⁻¹)) * ‖u‖ ^ 2) :
    ‖v‖ ≤ squeezingGraphBound * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (finiteSqueezing_product_le M) (sq_nonneg _))

/-- The finite-mode squeezing in number graph coordinates. -/
def finiteSqueezingGraph (M : ℕ) : Space →L[ℂ] Space :=
  finiteModeDilationGraphMap (finiteModeBasis M) (finiteModeCoupling M) (finiteModeCoupling_lt_one M)

theorem finiteSqueezingGraph_embedding (M : ℕ) (u : Space) :
    numberEmbedding (finiteSqueezingGraph M u) = finiteSqueezing M (numberEmbedding u) :=
  finiteModeDilationGraph_embedding _ _ _ u

theorem finiteSqueezingGraph_bound (M : ℕ) (u : Space) :
    ‖finiteSqueezingGraph M u‖ ≤ squeezingGraphBound * ‖u‖ :=
  graph_norm_bound M u _ (finiteModeDilationGraph_norm_sq_le (finiteModeBasis M)
    (finiteModeCoupling M) (finiteModeCoupling_lt_one M) u)

private def finiteInverseGraph (M : ℕ) (u : Space) : Space :=
  numberRootEquiv (finiteModePhysicalInverseNumberInput (finiteModeBasis M)
    (finiteModeCoupling M) (finiteModeCoupling_lt_one M) (numberInput u))

private theorem finiteInverseGraph_embedding (M : ℕ) (u : Space) :
    numberEmbedding (finiteInverseGraph M u) = (finiteSqueezing M).symm (numberEmbedding u) :=
  numberEmbedding_equiv _

private theorem finiteInverseGraph_bound (M : ℕ) (u : Space) :
    ‖finiteInverseGraph M u‖ ≤ squeezingGraphBound * ‖u‖ := by
  apply graph_norm_bound M
  rw [finiteInverseGraph, numberCoordinates_norm_sq, numberEmbedding_equiv, numberRootMap_equiv,
    numberCoordinates_norm_sq u]
  exact finiteModePhysicalInverseDilation_number_bound (finiteModeBasis M)
    (finiteModeCoupling M) (finiteModeCoupling_lt_one M) (numberInput u)

/-- A strong limit on Fock space lifts to the complete graph whenever
the approximating images satisfy a common graph norm bound. -/
private theorem lift_graph_limit (U : Space ≃ₗᵢ[ℂ] Space) (v : ℕ → Space → Space)
    (hbound : ∀ M u, ‖v M u‖ ≤ squeezingGraphBound * ‖u‖)
    (hlim : ∀ u, Tendsto (fun M => numberEmbedding (v M u)) atTop
      (𝓝 (U (numberEmbedding u)))) :
    ∃ T : Space →L[ℂ] Space, (∀ u, numberEmbedding (T u) = U (numberEmbedding u)) ∧
      ∀ u, ‖T u‖ ≤ squeezingGraphBound * ‖u‖ := by
  have hex (u : Space) : ∃ x : Space, ‖x‖ ≤ squeezingGraphBound * ‖u‖ ∧
      numberEmbedding x = U (numberEmbedding u) := by
    obtain ⟨σ, hσ, x, hx, hw, _⟩ := InnerProductSpace.exists_weak_subsequence_of_bounded
      (𝕜 := ℂ) (fun M => v M u) (fun M => hbound M u)
    exact ⟨x, hx, (numberEmbedding.eq_map_of_weak_and_tendsto hw
      ((hlim u).comp hσ.tendsto_atTop)).symm⟩
  choose T hT hU using hex
  let L : Space →ₗ[ℂ] Space := {
    toFun := T
    map_add' := by
      intro u w
      apply numberEmbedding_injective
      rw [hU, map_add, map_add, map_add, hU, hU]
    map_smul' := by
      intro c u
      apply numberEmbedding_injective
      rw [hU, map_smul, map_smul, RingHom.id_apply, map_smul, hU] }
  exact ⟨L.mkContinuous squeezingGraphBound hT, hU, hT⟩

theorem exists_squeezingGraph :
    ∃ T : Space →L[ℂ] Space, (∀ u, numberEmbedding (T u) = squeezing (numberEmbedding u)) ∧
      ∀ u, ‖T u‖ ≤ squeezingGraphBound * ‖u‖ := by
  apply lift_graph_limit squeezing (fun M => finiteSqueezingGraph M) finiteSqueezingGraph_bound
  intro u
  simp only [finiteSqueezingGraph_embedding]
  exact finiteSqueezing_tendsto _

theorem exists_inverseSqueezingGraph :
    ∃ T : Space →L[ℂ] Space, (∀ u, numberEmbedding (T u) = squeezing.symm (numberEmbedding u)) ∧
      ∀ u, ‖T u‖ ≤ squeezingGraphBound * ‖u‖ := by
  apply lift_graph_limit squeezing.symm finiteInverseGraph finiteInverseGraph_bound
  intro u
  simp only [finiteInverseGraph_embedding]
  exact finiteSqueezing_symm_tendsto _

/-- Squeezing in the complete number graph coordinates. -/
def squeezingGraph : Space →L[ℂ] Space := exists_squeezingGraph.choose

@[simp] theorem squeezingGraph_embedding (u : Space) :
    numberEmbedding (squeezingGraph u) = squeezing (numberEmbedding u) :=
  exists_squeezingGraph.choose_spec.1 u

theorem squeezingGraph_bound (u : Space) :
    ‖squeezingGraph u‖ ≤ squeezingGraphBound * ‖u‖ :=
  exists_squeezingGraph.choose_spec.2 u

/-- Inverse squeezing in the same complete coordinates. -/
def inverseSqueezingGraph : Space →L[ℂ] Space := exists_inverseSqueezingGraph.choose

@[simp] theorem inverseSqueezingGraph_embedding (u : Space) :
    numberEmbedding (inverseSqueezingGraph u) = squeezing.symm (numberEmbedding u) :=
  exists_inverseSqueezingGraph.choose_spec.1 u

theorem inverseSqueezingGraph_bound (u : Space) :
    ‖inverseSqueezingGraph u‖ ≤ squeezingGraphBound * ‖u‖ :=
  exists_inverseSqueezingGraph.choose_spec.2 u

/-- Squeezing is a topological automorphism for the number graph norm. -/
def squeezingGraphEquiv : Space ≃L[ℂ] Space where
  toFun := squeezingGraph
  invFun := inverseSqueezingGraph
  map_add' := squeezingGraph.map_add
  map_smul' := squeezingGraph.map_smul
  left_inv u := by
    apply numberEmbedding_injective
    rw [inverseSqueezingGraph_embedding, squeezingGraph_embedding,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv u := by
    apply numberEmbedding_injective
    rw [squeezingGraph_embedding, inverseSqueezingGraph_embedding,
      LinearIsometryEquiv.apply_symm_apply]
  continuous_toFun := squeezingGraph.continuous
  continuous_invFun := inverseSqueezingGraph.continuous

theorem squeezing_mem_numberRoot_iff (u : Space) :
    squeezing u ∈ (numberPower (1/2)).domain ↔ u ∈ (numberPower (1/2)).domain := by
  change squeezing u ∈ ((numberPower (1/2)).domain : Set Space) ↔
    u ∈ ((numberPower (1/2)).domain : Set Space)
  rw [← numberEmbedding_range]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨inverseSqueezingGraph v, by rw [inverseSqueezingGraph_embedding, hv,
      LinearIsometryEquiv.symm_apply_apply]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨squeezingGraph v, squeezingGraph_embedding v⟩

/-- The restriction to the form domain preserves the ambient Fock norm. -/
def squeezingNumberRootEquiv : NumberRoot ≃ₗᵢ[ℂ] NumberRoot where
  toFun u := ⟨squeezing u.val, (squeezing_mem_numberRoot_iff u.val).mpr u.property⟩
  invFun u := ⟨squeezing.symm u.val, (squeezing_mem_numberRoot_iff _).mp (by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact u.property)⟩
  left_inv u := Subtype.ext (squeezing.symm_apply_apply u.val)
  right_inv u := Subtype.ext (squeezing.apply_symm_apply u.val)
  map_add' u v := Subtype.ext (squeezing.map_add u.val v.val)
  map_smul' c u := Subtype.ext (squeezing.map_smul c u.val)
  norm_map' u := squeezing.norm_map u.val

@[simp] theorem squeezingNumberRootEquiv_val (u : NumberRoot) :
    (squeezingNumberRootEquiv u).val = squeezing u.val := rfl

@[simp] theorem squeezingNumberRootEquiv_symm_val (u : NumberRoot) :
    (squeezingNumberRootEquiv.symm u).val = squeezing.symm u.val := rfl

theorem squeezingGraph_numberRootEquiv (u : NumberRoot) :
    squeezingGraph (numberRootEquiv u) = numberRootEquiv (squeezingNumberRootEquiv u) := by
  apply numberEmbedding_injective
  rw [squeezingGraph_embedding, numberEmbedding_equiv, numberEmbedding_equiv,
    squeezingNumberRootEquiv_val]

/-- Every graph-weak cluster point must have the same physical image.
Consequently the whole sequence converges weakly in graph coordinates. -/
theorem finiteSqueezingGraph_tendsto_weak (u v : Space) :
    Tendsto (fun M => ⟪finiteSqueezingGraph M u, v⟫_ℂ) atTop
      (𝓝 ⟪squeezingGraph u, v⟫_ℂ) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨σ, hσ, x, _, hw, _⟩ := InnerProductSpace.exists_weak_subsequence_of_bounded
    (𝕜 := ℂ) (fun n => finiteSqueezingGraph (ns n) u)
    (fun n => finiteSqueezingGraph_bound (ns n) u)
  have hs : Tendsto (fun n => numberEmbedding (finiteSqueezingGraph (ns (σ n)) u))
      atTop (𝓝 (numberEmbedding (squeezingGraph u))) := by
    simp only [finiteSqueezingGraph_embedding, squeezingGraph_embedding]
    exact ((finiteSqueezing_tendsto _).comp hns).comp hσ.tendsto_atTop
  have hx : squeezingGraph u = x :=
    numberEmbedding_injective (numberEmbedding.eq_map_of_weak_and_tendsto hw hs)
  rw [hx]
  exact ⟨σ, hw v⟩

end StrongCoupling.Bogoliubov
