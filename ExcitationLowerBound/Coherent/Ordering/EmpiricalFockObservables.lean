import StrongCoupling.Spatial.Fourier.Multipliers
import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels
import StrongCoupling.Spatial.Probability.FiniteCutoffCompression

/-!
# Empirical Fock Observables
-/

section

/-! Distinct-index empirical expectations on the original configuration sectors. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

/-- Sector symmetry makes every injective selection of k particle coordinates
have the same expectation. This is an identity on the original configuration L². -/
theorem symmetric_sector_kernel_integral_eq {k n : ℕ} (F : Coordinates k → ℝ)
    (f g : Fin k ↪ Fin n) (u : AmbientSector n)
    (hu : ∀ τ : Equiv.Perm (Fin n), permutationL2 n τ u = u) :
    (∫ Y, F (Y ∘ f)*‖u Y‖^2 ∂sectorMeasure n) =
      ∫ Y, F (Y ∘ g)*‖u Y‖^2 ∂sectorMeasure n := by
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  have hs := (permutation_fixed_iff n τ u).mp (hu τ)
  have hc := (coordinatePermutation_preserving n τ).integral_comp
    (coordinatePermutation n τ).measurableEmbedding (fun Y => F (Y ∘ f)*‖u Y‖^2)
  calc
    _ = ∫ Y, F (coordinatePermutation n τ Y ∘ f)*‖u (coordinatePermutation n τ Y)‖^2
        ∂sectorMeasure n := hc.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hs] with Y hY
      rw [hY]
      have he : coordinatePermutation n τ Y ∘ f = Y ∘ g := by
        funext j
        simp only [Function.comp_apply,coordinatePermutation_apply,hτ]
      rw [he]

/-- The literal distinct-index sum can be indexed by finite embeddings. -/
theorem empiricalDistinctTupleSum_eq_sum_embeddings {k n : ℕ}
    (F : Coordinates k → ℝ) (Y : Coordinates n) :
    Spatial.Analysis.empiricalDistinctTupleSum F Y = ∑ e : Fin k ↪ Fin n, F (Y ∘ e) := by
  classical
  unfold Spatial.Analysis.empiricalDistinctTupleSum
  refine Finset.sum_bij (fun a ha => (⟨a,(Finset.mem_filter.mp ha).2⟩ : Fin k ↪ Fin n)) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_univ _
  · intro a ha b hb hab
    exact congrArg (fun e : Fin k ↪ Fin n => (e : Fin k → Fin n)) hab
  · intro e he
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.injective⟩,rfl⟩
  · intro a ha
    rfl

/-- The exact falling-factorial multiplicity in the extraction identity. -/
theorem symmetric_sector_sum_injective_integrals {k m : ℕ} (F : Coordinates k → ℝ)
    (u : AmbientSector (m+k))
    (hu : ∀ τ : Equiv.Perm (Fin (m+k)), permutationL2 (m+k) τ u = u) :
    (∑ e : Fin k ↪ Fin (m+k), ∫ Y, F (Y ∘ e)*‖u Y‖^2 ∂sectorMeasure (m+k)) =
      ((m+k).descFactorial k:ℝ) *
        ∫ Y, F (fun j => Y (Fin.natAdd m j))*‖u Y‖^2 ∂sectorMeasure (m+k) := by
  let g : Fin k ↪ Fin (m+k) := ⟨Fin.natAdd m,by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change m+i.val = m+j.val at hh
    omega⟩
  have he (e : Fin k ↪ Fin (m+k)) := symmetric_sector_kernel_integral_eq F e g u hu
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul]
  rfl

/-- A pointwise bounded Borel kernel is integrable against the actual sector
probability density, including all diagonal kernel values. -/
theorem sector_kernel_density_integrable {k n : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (A : ℝ) (hbound : ∀ z, |F z| ≤ A)
    (e : Fin k → Fin n) (u : AmbientSector n) :
    Integrable (fun Y => F (Y ∘ e)*‖u Y‖^2) (sectorMeasure n) := by
  have hi : Integrable (fun Y => ‖u Y‖^2) (sectorMeasure n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  apply hi.bdd_mul (hF.comp (Measurable.of_eval (fun j => measurable_pi_apply (e j)))).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun Y => by simpa only [Real.norm_eq_abs,Function.comp_def] using hbound (Y ∘ e))

/-- The actual distinct empirical sector expectation has the exact falling
factorial coefficient used by the original extraction map. -/
theorem symmetric_sector_distinct_integral {k m : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (A : ℝ) (hbound : ∀ z, |F z| ≤ A)
    (u : AmbientSector (m+k))
    (hu : ∀ τ : Equiv.Perm (Fin (m+k)), permutationL2 (m+k) τ u = u) :
    (∫ Y, Spatial.Analysis.empiricalDistinctTupleSum F Y*‖u Y‖^2 ∂sectorMeasure (m+k)) =
      ((m+k).descFactorial k:ℝ) *
        ∫ Y, F (fun j => Y (Fin.natAdd m j))*‖u Y‖^2 ∂sectorMeasure (m+k) := by
  simp_rw [empiricalDistinctTupleSum_eq_sum_embeddings,Finset.sum_mul]
  calc
    _ = ∑ e : Fin k ↪ Fin (m+k), ∫ Y, F (Y ∘ e)*‖u Y‖^2 ∂sectorMeasure (m+k) :=
      integral_finsetSum Finset.univ (fun e he => sector_kernel_density_integrable F hF A hbound e u)
    _ = _ := symmetric_sector_sum_injective_integrals F u hu

/-- Real quadratic expectation of the literal extracted kernel multiplier. -/
theorem extractedKernelMultiplier_quadratic_re {k m : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) (A : ℝ) (hbound : ∀ z, |F z| ≤ A)
    (u : AmbientSector (m+k)) :
    (⟪u,extractedKernelMultiplier F hF A hbound m u⟫_ℂ).re =
      ∫ Y, F (fun j => Y (Fin.natAdd m j))*‖u Y‖^2 ∂sectorMeasure (m+k) := by
  rw [L2.inner_def]
  calc
    _ = ∫ Y, (⟪u Y,(extractedKernelMultiplier F hF A hbound m u) Y⟫_ℂ).re ∂sectorMeasure (m+k) :=
      (integral_re (L2.integrable_inner (𝕜 := ℂ) u _)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [extractedKernelMultiplier_ae F hF A hbound m u] with Y hY
      rw [←hY,inner_smul_right]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact congrArg (fun t : ℝ => F (fun j => Y (Fin.natAdd m j))*t)
        (norm_sq_eq_re_inner (𝕜 := ℂ) (u Y)).symm

/-- Scaling the original extraction coefficient gives exactly the distinct
empirical-sector multiplicity, with the manuscript alpha normalization. -/
theorem finiteExtractionCoefficient_sq_eq (α : ℝ) (k m : ℕ) :
    (finiteExtractionCoefficient α k m)^2 = ((α^2)⁻¹)^k * ((m+k).descFactorial k:ℝ) := by
  rw [finiteExtractionCoefficient,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul,
    Nat.mul_comm k 2,pow_mul,inv_pow]

/-- The scaled actual distinct empirical expectation equals the quadratic
form of the extraction and the literal kernel multiplier, sector by sector.
No new observable or Fock carrier is substituted. -/
theorem finiteCutoffExtraction_distinct_quadratic_identity
    (α A : ℝ) (k N : ℕ) (F : Coordinates (k+1) → ℝ) (hF : Measurable F)
    (hbound : ∀ z, |F z| ≤ A) (Φ : BosonicFockSpace) :
    let a := finiteCutoffExtraction α (k+1) N Φ
    (⟪a,finiteExtractionKernelMultiplier F hF A hbound N a⟫_ℂ).re =
      ((α^2)⁻¹)^(k+1) * ∑ m : Fin (N+1), ∫ Y,
        Spatial.Analysis.empiricalDistinctTupleSum F Y *
          ‖(SpatialInteraction.physicalSector (m.val+(k+1)) (Φ (m.val+(k+1)))) Y‖^2
            ∂sectorMeasure (m.val+(k+1)) := by
  dsimp only
  have hs (z : Fin (N+1) → ℂ) : (∑ m, z m).re = ∑ m, (z m).re :=
    map_sum Complex.reCLM z Finset.univ
  rw [PiLp.inner_apply,hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  let v := SpatialInteraction.physicalSector (m.val+(k+1)) (Φ (m.val+(k+1)))
  have hv : ∀ τ : Equiv.Perm (Fin (m.val+(k+1))),
      permutationL2 (m.val+(k+1)) τ v = v := by
    intro τ
    exact (Φ (m.val+k+1)).property τ
  have hd := symmetric_sector_distinct_integral F hF A hbound v hv
  change (⟪finiteCutoffExtraction α (k+1) N Φ m,
    extractedKernelMultiplier F hF A hbound m.val
      (finiteCutoffExtraction α (k+1) N Φ m)⟫_ℂ).re = _
  rw [finiteCutoffExtraction_apply,map_smul,inner_smul_left,inner_smul_right]
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rw [extractedKernelMultiplier_quadratic_re,hd]
  calc
    _ = (finiteExtractionCoefficient α (k+1) m.val)^2 *
        (∫ Y, F (fun j => Y (Fin.natAdd m.val j))*‖v Y‖^2 ∂sectorMeasure (m.val+(k+1))) := by
      dsimp only [v]
      ring
    _ = _ := by rw [finiteExtractionCoefficient_sq_eq]; ring

end Spatial.Bosons

end
end

section

/-! Literal distinct empirical observables on the original Fock multiplier
graph, with a finite number cutoff. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {k n : ℕ}

theorem measurable_empiricalDistinctTupleSum (F : Coordinates k → ℝ) (hF : Measurable F) :
    Measurable (fun Y : Coordinates n => Spatial.Analysis.empiricalDistinctTupleSum F Y) := by
  simp_rw [empiricalDistinctTupleSum_eq_sum_embeddings]
  exact Finset.measurable_sum _ (fun e _ => hF.comp
    (Measurable.of_eval (fun j => measurable_pi_apply (e j))))

theorem empiricalDistinctTupleSum_permutation (F : Coordinates k → ℝ)
    (Y : Coordinates n) (τ : Equiv.Perm (Fin n)) :
    Spatial.Analysis.empiricalDistinctTupleSum F (Y ∘ τ) =
      Spatial.Analysis.empiricalDistinctTupleSum F Y := by
  rw [empiricalDistinctTupleSum_eq_sum_embeddings,empiricalDistinctTupleSum_eq_sum_embeddings]
  let e : (Fin k ↪ Fin n) ≃ (Fin k ↪ Fin n) := Equiv.embeddingCongr (Equiv.refl _) τ
  exact e.sum_comp (fun a => F (Y ∘ a))

theorem abs_empiricalDistinctTupleSum_le (F : Coordinates k → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A) (Y : Coordinates n) :
    |Spatial.Analysis.empiricalDistinctTupleSum F Y| ≤ (n:ℝ)^k*A := by
  have hi : Function.Injective (fun e : Fin k ↪ Fin n => (e : Fin k → Fin n)) := by
    intro e f h
    exact DFunLike.coe_injective h
  have hc : (Fintype.card (Fin k ↪ Fin n):ℝ) ≤ (n:ℝ)^k := by
    have hn := Fintype.card_le_of_injective _ hi
    simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hn
  rw [empiricalDistinctTupleSum_eq_sum_embeddings]
  calc
    _ ≤ ∑ e : Fin k ↪ Fin n, |F (Y ∘ e)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Fin k ↪ Fin n, A := Finset.sum_le_sum (fun e _ => hbound _)
    _ = (Fintype.card (Fin k ↪ Fin n):ℝ)*A := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hA

/-- The actual bounded cutoff symbol, with the unscaled original particle
number and alpha^{-2k} empirical normalization. -/
def distinctEmpiricalCutoffSymbol (α : ℝ) (k N : ℕ) (F : Coordinates k → ℝ)
    (n : ℕ) (Y : Coordinates n) : ℝ :=
  if n ≤ N then ((α^2)⁻¹)^k*Spatial.Analysis.empiricalDistinctTupleSum F Y else 0

theorem distinctEmpiricalCutoffSymbol_measurable (α : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (n : ℕ) :
    Measurable (distinctEmpiricalCutoffSymbol α k N F n) := by
  unfold distinctEmpiricalCutoffSymbol
  split_ifs
  · exact measurable_const.mul (measurable_empiricalDistinctTupleSum F hF)
  · exact measurable_const

theorem distinctEmpiricalCutoffSymbol_bound (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (n : ℕ) (Y : Coordinates n) :
    |distinctEmpiricalCutoffSymbol α k N F n Y| ≤ ((α^2)⁻¹)^k*(N:ℝ)^k*A := by
  have hs : 0 ≤ ((α^2)⁻¹)^k := pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _
  unfold distinctEmpiricalCutoffSymbol
  split_ifs with hn
  · rw [abs_mul,abs_of_nonneg hs]
    calc
      _ ≤ ((α^2)⁻¹)^k*((n:ℝ)^k*A) :=
        mul_le_mul_of_nonneg_left (abs_empiricalDistinctTupleSum_le F A hA hbound Y) hs
      _ ≤ ((α^2)⁻¹)^k*((N:ℝ)^k*A) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) _) hA) hs
      _ = _ := by ring
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg hs (pow_nonneg (Nat.cast_nonneg _) _)) hA

theorem distinctEmpiricalCutoffSymbol_permutation (α : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    distinctEmpiricalCutoffSymbol α k N F n (fun i => Y (τ i)) =
      distinctEmpiricalCutoffSymbol α k N F n Y := by
  unfold distinctEmpiricalCutoffSymbol
  split_ifs
  · rw [show (fun i => Y (τ i)) = Y ∘ τ from rfl,empiricalDistinctTupleSum_permutation]
  · rfl

/-- Existing bounded symmetric multiplication on the original Fock space. -/
def distinctEmpiricalCutoffAction (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  SpatialInteraction.boundedFockAction (distinctEmpiricalCutoffSymbol α k N F)
    (distinctEmpiricalCutoffSymbol_measurable α k N F hF)
    (((α^2)⁻¹)^k*(N:ℝ)^k*A)
    (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _)
      (pow_nonneg (Nat.cast_nonneg _) _)) hA)
    (distinctEmpiricalCutoffSymbol_bound α A k N F hA hbound)
    (distinctEmpiricalCutoffSymbol_permutation α k N F)

theorem distinctEmpiricalCutoffAction_graph (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A) (u : BosonicFockSpace) :
    (u,distinctEmpiricalCutoffAction α A k N F hF hA hbound u) ∈
      (SpatialInteraction.fockRealMultiplier (distinctEmpiricalCutoffSymbol α k N F)).graph :=
  SpatialInteraction.boundedFockAction_graph _ _ _ _ _ _ u

/-- On an actual number-cutoff vector, the bounded action is in the graph
of the full empirical multiplier, not merely a replacement cutoff operator. -/
theorem distinctEmpiricalCutoffAction_full_graph (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A) (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    (u,distinctEmpiricalCutoffAction α A k N F hF hA hbound u) ∈
      (SpatialInteraction.fockRealMultiplier (fun n Y => ((α^2)⁻¹)^k*
        Spatial.Analysis.empiricalDistinctTupleSum F Y)).graph := by
  apply (SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _).mpr
  have hg := (SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _).mp
    (distinctEmpiricalCutoffAction_graph α A k N F hF hA hbound u)
  intro n
  by_cases hn : n ≤ N
  · simpa only [distinctEmpiricalCutoffSymbol,ite_eq_left hn] using hg n
  · have hz : u n = 0 := by
      have he := congrArg (fun v : BosonicFockSpace => v n) hu
      rw [cutoff_apply,ite_eq_right hn] at he
      exact he.symm
    have hp : SpatialInteraction.physicalSector n (u n) = 0 := by rw [hz,map_zero]
    have hh := hg n
    simp only [distinctEmpiricalCutoffSymbol,ite_eq_right hn,Complex.ofReal_zero,zero_smul] at hh
    filter_upwards [hh,Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sectorMeasure n)] with Y hY h0
    simp only [Pi.zero_apply] at h0
    rw [hp,h0,smul_zero]
    exact hY

/-- Exact sector expectation of the full original empirical multiplier. -/
theorem distinctEmpiricalCutoffAction_sector_quadratic (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A) (u : BosonicFockSpace) (hu : cutoff Sector N u = u)
    (n : ℕ) :
    (⟪u n,distinctEmpiricalCutoffAction α A k N F hF hA hbound u n⟫_ℂ).re =
      ((α^2)⁻¹)^k * ∫ Y, Spatial.Analysis.empiricalDistinctTupleSum F Y *
        ‖SpatialInteraction.physicalSector n (u n) Y‖^2 ∂sectorMeasure n := by
  let v := distinctEmpiricalCutoffAction α A k N F hF hA hbound u
  have ha := (SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _).mp
    (distinctEmpiricalCutoffAction_full_graph α A k N F hF hA hbound u hu) n
  rw [←(SpatialInteraction.physicalSector n).inner_map_map,L2.inner_def]
  calc
    _ = ∫ Y, (⟪SpatialInteraction.physicalSector n (u n) Y,
        SpatialInteraction.physicalSector n (v n) Y⟫_ℂ).re ∂sectorMeasure n :=
      (integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)).symm
    _ = ∫ Y, (((α^2)⁻¹)^k * Spatial.Analysis.empiricalDistinctTupleSum F Y) *
        ‖SpatialInteraction.physicalSector n (u n) Y‖^2 ∂sectorMeasure n := by
      apply integral_congr_ae
      filter_upwards [ha] with Y hY
      rw [←hY,inner_smul_right]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact congrArg (fun t : ℝ => (((α^2)⁻¹)^k * Spatial.Analysis.empiricalDistinctTupleSum F Y)*t)
        (norm_sq_eq_re_inner (𝕜 := ℂ) (SpatialInteraction.physicalSector n (u n) Y)).symm
    _ = _ := by simp_rw [mul_assoc]; rw [integral_const_mul]

/-- The original Fock quadratic form is the exact finite sum of physical
sector empirical expectations, with the scalar vacuum retained. -/
theorem distinctEmpiricalCutoffAction_quadratic_sum (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A) (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    (⟪u,distinctEmpiricalCutoffAction α A k N F hF hA hbound u⟫_ℂ).re =
      ((α^2)⁻¹)^k * ∑ n ∈ Finset.range (N+1), ∫ Y,
        Spatial.Analysis.empiricalDistinctTupleSum F Y *
          ‖SpatialInteraction.physicalSector n (u n) Y‖^2 ∂sectorMeasure n := by
  let v := distinctEmpiricalCutoffAction α A k N F hF hA hbound u
  have hs : ⟪u,v⟫_ℂ = ∑ n ∈ Finset.range (N+1), ⟪u n,v n⟫_ℂ := by
    calc
      _ = ⟪cutoff Sector N u,v⟫_ℂ := congrArg (fun w => ⟪w,v⟫_ℂ) hu.symm
      _ = _ := by rw [cutoff_sum,sum_inner]; simp only [lp.inner_single_left]
  have hr (z : ℕ → ℂ) : (∑ n ∈ Finset.range (N+1), z n).re =
      ∑ n ∈ Finset.range (N+1), (z n).re := map_sum Complex.reCLM z _
  change (⟪u,v⟫_ℂ).re = _
  rw [hs,hr,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  exact distinctEmpiricalCutoffAction_sector_quadratic α A k N F hF hA hbound u hu n

theorem empiricalDistinctTupleSum_eq_zero_of_lt {k n : ℕ} (hn : n < k)
    (F : Coordinates k → ℝ) (Y : Coordinates n) :
    Spatial.Analysis.empiricalDistinctTupleSum F Y = 0 := by
  let : IsEmpty (Fin k ↪ Fin n) := ⟨fun e => by
    have h := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_fin] at h
    omega⟩
  rw [empiricalDistinctTupleSum_eq_sum_embeddings]
  exact Finset.sum_eq_zero (fun e he => isEmptyElim e)

/-- The original empirical multiplier expectation is exactly the extraction
quadratic form. All low sectors vanish by absence of distinct tuples and all
high sectors vanish by the original number cutoff. -/
theorem distinctEmpiricalCutoffAction_eq_extraction_quadratic
    (α A : ℝ) (k N : ℕ) (F : Coordinates (k+1) → ℝ) (hF : Measurable F)
    (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A) (u : BosonicFockSpace)
    (hu : cutoff Sector N u = u) :
    (⟪u,distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound u⟫_ℂ).re =
      (⟪finiteCutoffExtraction α (k+1) N u,
        finiteExtractionKernelMultiplier F hF A hbound N
          (finiteCutoffExtraction α (k+1) N u)⟫_ℂ).re := by
  let f : ℕ → ℝ := fun n => ∫ Y, Spatial.Analysis.empiricalDistinctTupleSum F Y *
    ‖SpatialInteraction.physicalSector n (u n) Y‖^2 ∂sectorMeasure n
  have hlo (n : ℕ) (hn : n < k+1) : f n = 0 := by
    dsimp only [f]
    simp only [empiricalDistinctTupleSum_eq_zero_of_lt hn F,zero_mul,integral_zero]
  have hhi (n : ℕ) (hn : N < n) : f n = 0 := by
    have hz : u n = 0 := by
      have he := congrArg (fun v : BosonicFockSpace => v n) hu
      rw [cutoff_apply,ite_eq_right (by omega)] at he
      exact he.symm
    have hp : SpatialInteraction.physicalSector n (u n) = 0 := by rw [hz,map_zero]
    calc
      _ = ∫ _Y : Coordinates n, (0:ℝ) ∂sectorMeasure n := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sectorMeasure n)] with Y hY
        simp only [hp,hY,Pi.zero_apply,norm_zero,zero_pow (by omega : 2 ≠ 0),mul_zero]
      _ = 0 := integral_zero _ _
  have hhead : ∑ n ∈ Finset.range (k+1), f n = 0 :=
    Finset.sum_eq_zero (fun n hn => hlo n (Finset.mem_range.mp hn))
  have htail : ∑ n ∈ Finset.range (k+1), f (N+1+n) = 0 :=
    Finset.sum_eq_zero (fun n hn => hhi _ (by omega))
  have hs : (∑ n ∈ Finset.range (N+1), f n) =
      ∑ m : Fin (N+1), f (m.val+(k+1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => f (m+(k+1)))]
    have h1 := Finset.sum_range_add f (N+1) (k+1)
    have h2 := Finset.sum_range_add f (k+1) (N+1)
    rw [htail,add_zero] at h1
    rw [hhead,zero_add] at h2
    have he : (N+1)+(k+1) = (k+1)+(N+1) := by omega
    rw [he,h2] at h1
    rw [←h1]
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    omega
  rw [distinctEmpiricalCutoffAction_quadratic_sum α A (k+1) N F hF hA hbound u hu,
    finiteCutoffExtraction_distinct_quadratic_identity]
  exact congrArg (fun r : ℝ => ((α^2)⁻¹)^(k+1)*r) hs

/-- Compression of the literal original distinct empirical observable by
the actual retained-mode slot projection, with the source constant. -/
theorem distinctEmpiricalCutoffAction_compression_error {J : Type*} {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C A : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A) (u : PhononNumberFormGraph)
    (hu : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u) =
      numberDomainEmbedding (1/2) (by norm_num) u) :
    let Φ := numberDomainEmbedding (1/2) (by norm_num) u
    let p := finiteCutoffRetainedExtraction b α (k+1) N Φ
    |(⟪Φ,distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound Φ⟫_ℂ).re -
      (⟪p,finiteExtractionKernelMultiplier F hF A hbound N p⟫_ℂ).re| ≤
        2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A*‖Φ‖*
          Real.sqrt ((α^2)⁻¹*finiteModeComplementNumberEnergy b u) := by
  dsimp only
  rw [distinctEmpiricalCutoffAction_eq_extraction_quadratic α A k N F hF hA hbound _ hu]
  exact finiteCutoffExtraction_kernel_compression_error b α C A k N hα hC hN F hF hA hbound u hu

end Spatial.Bosons

end
end
