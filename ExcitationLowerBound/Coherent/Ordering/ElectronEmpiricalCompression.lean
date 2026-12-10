import ExcitationLowerBound.Coherent.Measure.CoherentJointLaw
import ExcitationLowerBound.Coherent.Ordering.EmpiricalFockObservables
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels

/-!
# Electron Empirical Compression
-/

section

/-! The literal full empirical polynomial as an original Fock multiplier,
with its exact cutoff action and repeated-index symbol bound. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Bosons
open Spatial.Analysis
variable {k : ℕ}

/-- The original empirical polynomial, including every diagonal value of F. -/
def empiricalPolynomialSymbol (α : ℝ) (k : ℕ) (F : Coordinates k → ℝ)
    (n : ℕ) (Y : Coordinates n) : ℝ :=
  densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α Y)

/-- Literal original maximal real Fock multiplier, before any cutoff. -/
def empiricalPolynomialObservable (α : ℝ) (k : ℕ) (F : Coordinates k → ℝ) :=
  SpatialInteraction.fockRealMultiplier (empiricalPolynomialSymbol α k F)

def empiricalPolynomialCutoffSymbol (α : ℝ) (k N : ℕ) (F : Coordinates k → ℝ)
    (n : ℕ) (Y : Coordinates n) : ℝ :=
  if n ≤ N then empiricalPolynomialSymbol α k F n Y else 0

theorem empiricalPolynomialCutoffSymbol_measurable (α : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (n : ℕ) :
    Measurable (empiricalPolynomialCutoffSymbol α k N F n) := by
  unfold empiricalPolynomialCutoffSymbol empiricalPolynomialSymbol
  split_ifs
  · exact measurable_densityPolynomialObservable_empirical α F hF
  · exact measurable_const

theorem empiricalPolynomialCutoffSymbol_bound (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (n : ℕ) (Y : Coordinates n) :
    |empiricalPolynomialCutoffSymbol α k N F n Y| ≤ ((α^2)⁻¹)^k*(N:ℝ)^k*A := by
  have hs : 0 ≤ ((α^2)⁻¹)^k := pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _
  unfold empiricalPolynomialCutoffSymbol empiricalPolynomialSymbol
  split_ifs with hn
  · rw [densityPolynomialObservable_empirical_eq_sum,abs_mul,abs_of_nonneg hs]
    calc
      _ ≤ ((α^2)⁻¹)^k*((n:ℝ)^k*A) :=
        mul_le_mul_of_nonneg_left (abs_empiricalTupleSum_le F Y A hA hbound) hs
      _ ≤ ((α^2)⁻¹)^k*((N:ℝ)^k*A) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) _) hA) hs
      _ = _ := by ring
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg hs (pow_nonneg (Nat.cast_nonneg _) _)) hA

theorem empiricalPolynomialCutoffSymbol_permutation (α : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    empiricalPolynomialCutoffSymbol α k N F n (fun i => Y (τ i)) =
      empiricalPolynomialCutoffSymbol α k N F n Y := by
  unfold empiricalPolynomialCutoffSymbol empiricalPolynomialSymbol
  split_ifs
  · exact densityPolynomialObservable_empirical_permutation α F Y τ
  · rfl

/-- The cutoff action on the same original Fock carrier. -/
def empiricalPolynomialCutoffAction (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A) :
    BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  SpatialInteraction.boundedFockAction (empiricalPolynomialCutoffSymbol α k N F)
    (empiricalPolynomialCutoffSymbol_measurable α k N F hF)
    (((α^2)⁻¹)^k*(N:ℝ)^k*A)
    (mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _)
      (pow_nonneg (Nat.cast_nonneg _) _)) hA)
    (empiricalPolynomialCutoffSymbol_bound α A k N F hA hbound)
    (empiricalPolynomialCutoffSymbol_permutation α k N F)

theorem empiricalPolynomialCutoffAction_graph (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (u : BosonicFockSpace) :
    (u,empiricalPolynomialCutoffAction α A k N F hF hA hbound u) ∈
      (SpatialInteraction.fockRealMultiplier (empiricalPolynomialCutoffSymbol α k N F)).graph :=
  SpatialInteraction.boundedFockAction_graph _ _ _ _ _ _ u

/-- Original cutoff vectors lie in the graph of the full literal observable. -/
theorem empiricalPolynomialCutoffAction_full_graph (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    (u,empiricalPolynomialCutoffAction α A k N F hF hA hbound u) ∈
      (empiricalPolynomialObservable α k F).graph := by
  unfold empiricalPolynomialObservable
  apply (SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _).mpr
  have hg := (SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _).mp
    (empiricalPolynomialCutoffAction_graph α A k N F hF hA hbound u)
  intro n
  by_cases hn : n ≤ N
  · simpa only [empiricalPolynomialCutoffSymbol,ite_eq_left hn] using hg n
  · have hz : u n = 0 := by
      have he := congrArg (fun v : BosonicFockSpace => v n) hu
      rw [cutoff_apply,ite_eq_right hn] at he
      exact he.symm
    have hp : SpatialInteraction.physicalSector n (u n) = 0 := by rw [hz,map_zero]
    have hh := hg n
    simp only [empiricalPolynomialCutoffSymbol,ite_eq_right hn,Complex.ofReal_zero,zero_smul] at hh
    filter_upwards [hh,Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sectorMeasure n)] with Y hY h0
    simp only [Pi.zero_apply] at h0
    rw [hp,h0,smul_zero]
    exact hY

/-- The verified literal repeated-index bound on the actual cutoff symbols. -/
theorem empiricalPolynomialCutoffSymbol_collision_bound (hk : 0 < k)
    (α C A : ℝ) (N : ℕ) (hα : 0 < α) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hN : (N:ℝ) ≤ C*α^2) (F : Coordinates k → ℝ) (hbound : ∀ z, |F z| ≤ A)
    (n : ℕ) (Y : Coordinates n) :
    |empiricalPolynomialCutoffSymbol α k N F n Y - distinctEmpiricalCutoffSymbol α k N F n Y| ≤
      (k.choose 2:ℝ)*C^(k-1)*(α^2)⁻¹*A := by
  by_cases hn : n ≤ N
  · have hc : (n:ℝ)/α^2 ≤ C :=
      (div_le_iff₀ (sq_pos_of_pos hα)).mpr ((Nat.cast_le.mpr hn).trans hN)
    simpa only [empiricalPolynomialCutoffSymbol,empiricalPolynomialSymbol,distinctEmpiricalCutoffSymbol,ite_eq_left hn] using
      empiricalDensityPolynomial_collision_bound hk α C hα hC F Y A hA hbound hc
  · simp only [empiricalPolynomialCutoffSymbol,distinctEmpiricalCutoffSymbol,ite_eq_right hn,sub_self,abs_zero]
    positivity

end Spatial.Bosons

end
end

section

/-! The literal repeated-index difference on the original Fock carrier,
including its full operator norm bound from the exact configuration estimate. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Bosons
variable {k : ℕ}

/-- Existing bounded Fock multiplication has its stated uniform symbol norm. -/
theorem boundedFockAction_norm_le
    (m : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (m n)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n Y, |m n Y| ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i)) = m n Y) :
    ‖SpatialInteraction.boundedFockAction m hm C hC hb hp‖ ≤ C :=
  Spatial.HilbertSpace.diagonalMap_opNorm (SpatialInteraction.boundedFockSector m hm C hb hp) hC
    (SpatialInteraction.boundedFockSector_norm m hm C hC hb hp)

def empiricalCollisionConstant (k : ℕ) (C α A : ℝ) : ℝ :=
  (k.choose 2:ℝ)*C^(k-1)*(α^2)⁻¹*A

theorem empiricalCollisionConstant_nonneg (k : ℕ) (C α A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    0 ≤ empiricalCollisionConstant k C α A := by
  unfold empiricalCollisionConstant
  positivity

def empiricalCollisionCutoffSymbol (α : ℝ) (k N : ℕ) (F : Coordinates k → ℝ)
    (n : ℕ) (Y : Coordinates n) : ℝ :=
  empiricalPolynomialCutoffSymbol α k N F n Y - distinctEmpiricalCutoffSymbol α k N F n Y

theorem empiricalCollisionCutoffSymbol_measurable (α : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (n : ℕ) :
    Measurable (empiricalCollisionCutoffSymbol α k N F n) :=
  (empiricalPolynomialCutoffSymbol_measurable α k N F hF n).sub
    (distinctEmpiricalCutoffSymbol_measurable α k N F hF n)

theorem empiricalCollisionCutoffSymbol_permutation (α : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    empiricalCollisionCutoffSymbol α k N F n (fun i => Y (τ i)) = empiricalCollisionCutoffSymbol α k N F n Y := by
  unfold empiricalCollisionCutoffSymbol
  rw [empiricalPolynomialCutoffSymbol_permutation,distinctEmpiricalCutoffSymbol_permutation]

/-- Bounded action of the actual full-minus-distinct symbol. -/
def empiricalCollisionCutoffAction (hk : 0 < k) (α C A : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hA : 0 ≤ A) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hbound : ∀ z, |F z| ≤ A) :
    BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  SpatialInteraction.boundedFockAction (empiricalCollisionCutoffSymbol α k N F)
    (empiricalCollisionCutoffSymbol_measurable α k N F hF)
    (empiricalCollisionConstant k C α A) (empiricalCollisionConstant_nonneg k C α A hC hA)
    (empiricalPolynomialCutoffSymbol_collision_bound hk α C A N hα hC hA hN F hbound)
    (empiricalCollisionCutoffSymbol_permutation α k N F)

theorem empiricalPolynomialCutoffAction_sub_distinct_apply (hk : 0 < k)
    (α C A : ℝ) (N : ℕ) (hα : 0 < α) (hC : 0 ≤ C) (hA : 0 ≤ A) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hbound : ∀ z, |F z| ≤ A) (u : BosonicFockSpace) :
    empiricalPolynomialCutoffAction α A k N F hF hA hbound u -
      distinctEmpiricalCutoffAction α A k N F hF hA hbound u =
      empiricalCollisionCutoffAction hk α C A N hα hC hA hN F hF hbound u := by
  apply (SpatialInteraction.fockRealMultiplier (empiricalCollisionCutoffSymbol α k N F)).mem_graph_snd_inj ?_
    (SpatialInteraction.boundedFockAction_graph _ _ _ _ _ _ u) rfl
  apply (SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _).mpr
  intro n
  have hf := (SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _).mp
    (empiricalPolynomialCutoffAction_graph α A k N F hF hA hbound u) n
  have hd := (SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _).mp
    (distinctEmpiricalCutoffAction_graph α A k N F hF hA hbound u) n
  have he : SpatialInteraction.physicalSector n
      ((empiricalPolynomialCutoffAction α A k N F hF hA hbound u - distinctEmpiricalCutoffAction α A k N F hF hA hbound u) n) =
      SpatialInteraction.physicalSector n (empiricalPolynomialCutoffAction α A k N F hF hA hbound u n) -
        SpatialInteraction.physicalSector n (distinctEmpiricalCutoffAction α A k N F hF hA hbound u n) := by
    simp only [lp.coeFn_sub,Pi.sub_apply,map_sub]
  filter_upwards [hf,hd,Lp.coeFn_sub
    (SpatialInteraction.physicalSector n (empiricalPolynomialCutoffAction α A k N F hF hA hbound u n))
    (SpatialInteraction.physicalSector n (distinctEmpiricalCutoffAction α A k N F hF hA hbound u n))] with Y hf hd hs
  rw [he,hs]
  simp only [empiricalCollisionCutoffSymbol,Complex.ofReal_sub,sub_smul]
  rw [hf,hd]
  simp only [Pi.sub_apply]

/-- The actual original full and distinct empirical actions differ by the
source collision constant, in full operator norm. -/
theorem empiricalPolynomialCutoffAction_sub_distinct_norm_le (hk : 0 < k)
    (α C A : ℝ) (N : ℕ) (hα : 0 < α) (hC : 0 ≤ C) (hA : 0 ≤ A) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hbound : ∀ z, |F z| ≤ A) :
    ‖empiricalPolynomialCutoffAction α A k N F hF hA hbound - distinctEmpiricalCutoffAction α A k N F hF hA hbound‖ ≤
      empiricalCollisionConstant k C α A := by
  have he : empiricalPolynomialCutoffAction α A k N F hF hA hbound - distinctEmpiricalCutoffAction α A k N F hF hA hbound =
      empiricalCollisionCutoffAction hk α C A N hα hC hA hN F hF hbound := by
    apply ContinuousLinearMap.ext
    intro u
    exact empiricalPolynomialCutoffAction_sub_distinct_apply hk α C A N hα hC hA hN F hF hbound u
  rw [he]
  exact boundedFockAction_norm_le _ _ _ _ _ _

end Spatial.Bosons

end
end

section

/-! The extraction/compression estimates on the original electron
L² space, using the original number-form graph and complementary number form. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Integration of the original complementary number form on an actual
Bochner number-graph representative. No number or momentum domain is added. -/
theorem electronComplementNumberEnergy_integral
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun x => finiteModeComplementNumberEnergy b (U x)) ∧
    (∫ x, finiteModeComplementNumberEnergy b (U x)) =
      ‖numberHalfMap.compLpL 2 volume U‖^2 -
        ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2 := by
  let n := numberHalfMap.compLpL 2 volume U
  let a (j : Fin d) := (ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U
  have hiN : Integrable (fun x : Spatial.EuclideanSpace3 => ‖n x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp n).aestronglyMeasurable).mp (Lp.memLp n)
  have hiA (j : Fin d) : Integrable (fun x : Spatial.EuclideanSpace3 => ‖a j x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (a j)).aestronglyMeasurable).mp (Lp.memLp (a j))
  have hA : ∀ᵐ x ∂volume, ∀ j : Fin d, a j x = ordinaryAnnihilationHalfMap (b (Sum.inl j)) (U x) :=
    ae_all_iff.mpr (fun j => (ordinaryAnnihilationHalfMap (b (Sum.inl j))).coeFn_compLpL U)
  have he : (fun x => ‖n x‖^2 - ∑ j : Fin d, ‖a j x‖^2) =ᵐ[volume]
      (fun x => finiteModeComplementNumberEnergy b (U x)) := by
    filter_upwards [numberHalfMap.coeFn_compLpL U,hA] with x hn ha
    dsimp only [finiteModeComplementNumberEnergy]
    change ‖n x‖^2 - ∑ j : Fin d, ‖a j x‖^2 = _
    rw [hn]
    simp_rw [ha]
  have hi := hiN.sub (integrable_finsetSum (Finset.univ : Finset (Fin d)) (fun j _ => hiA j))
  refine ⟨hi.congr he,?_⟩
  calc
    _ = ∫ x, ‖n x‖^2 - ∑ j : Fin d, ‖a j x‖^2 := integral_congr_ae he.symm
    _ = (∫ x, ‖n x‖^2) - ∑ j : Fin d, ∫ x, ‖a j x‖^2 := by
      rw [integral_sub hiN (integrable_finsetSum (Finset.univ : Finset (Fin d)) (fun j _ => hiA j)),
        integral_finsetSum _ (fun j _ => hiA j)]
    _ = _ := by simp_rw [←l2_norm_sq (𝕜 := ℂ)]; rfl

/-- Sharp compression norm bound on the original electron/Fock space. -/
theorem finiteCutoffExtraction_electron_compression_norm_sq_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    let Φ := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    ‖(finiteCutoffExtraction α (k+1) N).compLpL 2 volume Φ -
      (finiteCutoffRetainedExtraction b α (k+1) N).compLpL 2 volume Φ‖^2 ≤
      ((k+1:ℕ):ℝ)*C^k*(α^2)⁻¹ *
        (‖numberHalfMap.compLpL 2 volume U‖^2 -
          ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) := by
  let Φ := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let a := (finiteCutoffExtraction α (k+1) N).compLpL 2 volume Φ
  let p := (finiteCutoffRetainedExtraction b α (k+1) N).compLpL 2 volume Φ
  let K : ℝ := ((k+1:ℕ):ℝ)*C^k*(α^2)⁻¹
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => ‖(a-p) x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (a-p)).aestronglyMeasurable).mp (Lp.memLp (a-p))
  have hQ := electronComplementNumberEnergy_integral b U
  have hc := (cutoff Sector N).coeFn_compLpL Φ
  change (cutoff Sector N).compLpL 2 volume Φ = Φ at hU
  rw [hU] at hc
  have hp : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖(a-p) x‖^2 ≤ K*finiteModeComplementNumberEnergy b (U x) := by
    filter_upwards [Lp.coeFn_sub a p,(finiteCutoffExtraction α (k+1) N).coeFn_compLpL Φ,
      (finiteCutoffRetainedExtraction b α (k+1) N).coeFn_compLpL Φ,
      (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,hc] with x hs ha hp he hc
    simp only [Pi.sub_apply] at hs
    change ‖(a-p) x‖^2 ≤ _
    rw [hs,ha,hp,he]
    have hcut : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) (U x)) =
        numberDomainEmbedding (1/2) (by norm_num) (U x) := by rw [←he]; exact hc.symm
    exact finiteCutoffExtraction_compression_norm_sq_le b α C k N hα hC hN (U x) hcut
  change ‖a-p‖^2 ≤ K*_
  calc
    _ = ∫ x, ‖(a-p) x‖^2 := l2_norm_sq (𝕜 := ℂ) (a-p)
    _ ≤ ∫ x, K*finiteModeComplementNumberEnergy b (U x) := integral_mono_ae hi (hQ.1.const_mul K) hp
    _ = _ := by rw [integral_const_mul,hQ.2]

/-- The actual electron amplification of the retained extraction contracts
the extraction norm, without any number-domain assumption. -/
theorem finiteCutoffRetainedExtraction_electron_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k N : ℕ)
    (Φ : ElectronPhononSpace) :
    ‖(finiteCutoffRetainedExtraction b α k N).compLpL 2 volume Φ‖ ≤
      ‖(finiteCutoffExtraction α k N).compLpL 2 volume Φ‖ := by
  let a := (finiteCutoffExtraction α k N).compLpL 2 volume Φ
  let p := (finiteCutoffRetainedExtraction b α k N).compLpL 2 volume Φ
  have ha : Integrable (fun x : Spatial.EuclideanSpace3 => ‖a x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp a).aestronglyMeasurable).mp (Lp.memLp a)
  have hp : Integrable (fun x : Spatial.EuclideanSpace3 => ‖p x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp p).aestronglyMeasurable).mp (Lp.memLp p)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq (𝕜 := ℂ) p,l2_norm_sq (𝕜 := ℂ) a]
  apply integral_mono_ae hp ha
  filter_upwards [(finiteCutoffExtraction α k N).coeFn_compLpL Φ,
    (finiteCutoffRetainedExtraction b α k N).coeFn_compLpL Φ] with x hax hpx
  rw [hax,hpx]
  exact pow_le_pow_left₀ (norm_nonneg _) (finiteCutoffRetainedExtraction_norm_le b α k N (Φ x)) 2

/-- The source norm compression bound for each actual localized moving-frame
state; its right hand side is the previously verified localized N_Q form. -/
theorem localized_finiteCutoffExtraction_compression_norm_sq_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C L : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) :
    let Φ := inverseFrameLocalizedElectronState b L
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y
    ‖(finiteCutoffExtraction α (k+1) N).compLpL 2 volume Φ -
      (finiteCutoffRetainedExtraction b α (k+1) N).compLpL 2 volume Φ‖^2 ≤
        ((k+1:ℕ):ℝ)*C^k*(α^2)⁻¹ * localizedComplementNumberEnergy b L U y := by
  have hc : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y)) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y) := by
    rw [inverseFrameLocalizedElectronNumberGraph_embedding]
    exact inverseFrameLocalizedElectronState_cutoff b L N _ hU y
  have h := finiteCutoffExtraction_electron_compression_norm_sq_le b α C k N hα hC hN
    (inverseFrameLocalizedElectronNumberGraph b L U y) hc
  dsimp only at h ⊢
  rw [inverseFrameLocalizedElectronNumberGraph_embedding] at h
  exact h

/-- Exact empirical/extraction quadratic identity on the original electron
space, obtained by the existing Bochner amplification and sector symmetry. -/
theorem finiteCutoffExtraction_electron_distinct_quadratic_identity
    (α A : ℝ) (k N : ℕ) (F : Coordinates (k+1) → ℝ) (hF : Measurable F)
    (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A) (Φ : ElectronPhononSpace)
    (hΦ : (cutoff Sector N).compLpL 2 volume Φ = Φ) :
    let a := (finiteCutoffExtraction α (k+1) N).compLpL 2 volume Φ
    (⟪Φ,(distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume Φ⟫_ℂ).re =
      (⟪a,(finiteExtractionKernelMultiplier F hF A hbound N).compLpL 2 volume a⟫_ℂ).re := by
  let G := distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound
  let M := finiteExtractionKernelMultiplier F hF A hbound N
  let a := (finiteCutoffExtraction α (k+1) N).compLpL 2 volume Φ
  have hc := (cutoff Sector N).coeFn_compLpL Φ
  rw [hΦ] at hc
  change (⟪Φ,G.compLpL 2 volume Φ⟫_ℂ).re = (⟪a,M.compLpL 2 volume a⟫_ℂ).re
  calc
    _ = ∫ x, (⟪Φ x,(G.compLpL 2 volume Φ) x⟫_ℂ).re :=
      (integral_re (L2.integrable_inner (𝕜 := ℂ) Φ _)).symm
    _ = ∫ x, (⟪a x,(M.compLpL 2 volume a) x⟫_ℂ).re := by
      apply integral_congr_ae
      filter_upwards [G.coeFn_compLpL Φ,(finiteCutoffExtraction α (k+1) N).coeFn_compLpL Φ,
        M.coeFn_compLpL a,hc] with x hg ha hm hc
      rw [hg,hm,ha]
      exact distinctEmpiricalCutoffAction_eq_extraction_quadratic α A k N F hF hA hbound (Φ x) hc.symm
    _ = _ := integral_re (L2.integrable_inner (𝕜 := ℂ) a _)

private theorem electron_quadratic_pairing_difference_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : H →L[ℂ] H)
    (a p : H) (hp : ‖p‖ ≤ ‖a‖) :
    ‖⟪a,M a⟫_ℂ-⟪p,M p⟫_ℂ‖ ≤ 2*‖M‖*‖a‖*‖a-p‖ := by
  let w := a-p
  have he : ⟪a,M a⟫_ℂ-⟪p,M p⟫_ℂ = ⟪w,M a⟫_ℂ+⟪p,M w⟫_ℂ := by
    dsimp only [w]
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  calc
    _ = ‖⟪w,M a⟫_ℂ+⟪p,M w⟫_ℂ‖ := congrArg norm he
    _ ≤ ‖⟪w,M a⟫_ℂ‖+‖⟪p,M w⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖w‖*‖M a‖+‖p‖*‖M w‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖w‖*(‖M‖*‖a‖)+‖p‖*(‖M‖*‖w‖) := add_le_add
      (mul_le_mul_of_nonneg_left (M.le_opNorm a) (norm_nonneg w))
      (mul_le_mul_of_nonneg_left (M.le_opNorm w) (norm_nonneg p))
    _ ≤ ‖w‖*(‖M‖*‖a‖)+‖a‖*(‖M‖*‖w‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg M) (norm_nonneg w)))
    _ = _ := by change ‖w‖*(‖M‖*‖a‖)+‖a‖*(‖M‖*‖w‖) = 2*‖M‖*‖a‖*‖w‖; ring

private theorem electron_compression_sqrt_constant (C : ℝ) (k : ℕ) (hC : 0 ≤ C) :
    Real.sqrt (C^(k+1))*Real.sqrt (((k+1:ℕ):ℝ)*C^k) =
      Real.sqrt ((k+1:ℕ):ℝ)*C^k*Real.sqrt C := by
  have h1 : Real.sqrt (C^(k+1)) = Real.sqrt (C^k)*Real.sqrt C := by
    rw [pow_succ,Real.sqrt_mul (pow_nonneg hC k)]
  have h2 : Real.sqrt (((k+1:ℕ):ℝ)*C^k) =
      Real.sqrt ((k+1:ℕ):ℝ)*Real.sqrt (C^k) := Real.sqrt_mul (Nat.cast_nonneg _) (C^k)
  have h3 : Real.sqrt (C^k)*Real.sqrt (C^k) = C^k := by
    simpa only [pow_two] using Real.sq_sqrt (pow_nonneg hC k)
  calc
    _ = Real.sqrt ((k+1:ℕ):ℝ)*(Real.sqrt (C^k)*Real.sqrt (C^k))*Real.sqrt C := by rw [h1,h2]; ring
    _ = _ := by rw [h3]

theorem finiteCutoffExtraction_electron_quadratic_compression_error
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C A : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (M : PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+(k+1))) →L[ℂ]
      PiLp 2 (fun m : Fin (N+1) => AmbientSector (m.val+(k+1))))
    (hM : ‖M‖ ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    let Φ := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    let a := (finiteCutoffExtraction α (k+1) N).compLpL 2 volume Φ
    let p := (finiteCutoffRetainedExtraction b α (k+1) N).compLpL 2 volume Φ
    |(⟪a,M.compLpL 2 volume a⟫_ℂ-⟪p,M.compLpL 2 volume p⟫_ℂ).re| ≤
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^k*Real.sqrt C*A*‖Φ‖*
        Real.sqrt ((α^2)⁻¹*(‖numberHalfMap.compLpL 2 volume U‖^2 - ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2)) := by
  let Φ := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let a := (finiteCutoffExtraction α (k+1) N).compLpL 2 volume Φ
  let p := (finiteCutoffRetainedExtraction b α (k+1) N).compLpL 2 volume Φ
  let t := (α^2)⁻¹*(‖numberHalfMap.compLpL 2 volume U‖^2 - ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2)
  have hQ0 : 0 ≤ (‖numberHalfMap.compLpL 2 volume U‖^2 - ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) := by
    rw [←(electronComplementNumberEnergy_integral b U).2]
    exact integral_nonneg (fun x => finiteModeComplementNumberEnergy_nonneg b (U x))
  have ht : 0 ≤ t := mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hQ0
  have hMx : ‖M.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)‖ ≤ A :=
    (ContinuousLinearMap.norm_compLpL_le M).trans hM
  have hA : 0 ≤ A := (norm_nonneg M).trans hM
  have ha2 := finiteCutoffExtraction_electron_norm_sq_le α C (k+1) N hα hC hN Φ hU
  have ha : ‖a‖ ≤ Real.sqrt (C^(k+1))*‖Φ‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [a,mul_pow,Real.sq_sqrt (pow_nonneg hC _)] using ha2
  have hd2 := finiteCutoffExtraction_electron_compression_norm_sq_le b α C k N hα hC hN U hU
  have hd : ‖a-p‖ ≤ Real.sqrt (((k+1:ℕ):ℝ)*C^k)*Real.sqrt t := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC _)),Real.sq_sqrt ht]
    simpa only [a,p,t,Φ,mul_assoc] using hd2
  have hp : ‖p‖ ≤ ‖a‖ := finiteCutoffRetainedExtraction_electron_norm_le b α (k+1) N Φ
  have hma : ‖M.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)‖*‖a‖ ≤ A*(Real.sqrt (C^(k+1))*‖Φ‖) :=
    mul_le_mul hMx ha (norm_nonneg _) hA
  have hprod := mul_le_mul hma hd (norm_nonneg (a-p))
    (mul_nonneg hA (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  have hscaled := mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2)
  have hscalar : 2*(A*(Real.sqrt (C^(k+1))*‖Φ‖)*
      (Real.sqrt (((k+1:ℕ):ℝ)*C^k)*Real.sqrt t)) =
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^k*Real.sqrt C*A*‖Φ‖*Real.sqrt t := by
    calc
      _ = 2*(Real.sqrt (C^(k+1))*Real.sqrt (((k+1:ℕ):ℝ)*C^k))*A*‖Φ‖*Real.sqrt t := by ring
      _ = _ := by rw [electron_compression_sqrt_constant C k hC]; ring
  calc
    _ ≤ ‖⟪a,M.compLpL 2 volume a⟫_ℂ-⟪p,M.compLpL 2 volume p⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ 2*‖M.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)‖*‖a‖*‖a-p‖ := electron_quadratic_pairing_difference_norm_le (M.compLpL 2 volume) a p hp
    _ ≤ _ := by
      have hs : 2*‖M.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)‖*‖a‖*‖a-p‖ ≤ 2*(A*(Real.sqrt (C^(k+1))*‖Φ‖)*
          (Real.sqrt (((k+1:ℕ):ℝ)*C^k)*Real.sqrt t)) := by simpa only [mul_assoc] using hscaled
      exact hs.trans_eq hscalar

/-- The exact compression error for the literal original empirical
observable on the electron/Fock space. -/
theorem distinctEmpiricalCutoffAction_electron_compression_error
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C A : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    let Φ := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    let p := (finiteCutoffRetainedExtraction b α (k+1) N).compLpL 2 volume Φ
    |(⟪Φ,(distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume Φ⟫_ℂ).re -
      (⟪p,(finiteExtractionKernelMultiplier F hF A hbound N).compLpL 2 volume p⟫_ℂ).re| ≤
        2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A*‖Φ‖*
          Real.sqrt ((α^2)⁻¹*(‖numberHalfMap.compLpL 2 volume U‖^2 -
            ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2)) := by
  have h := finiteCutoffExtraction_electron_quadratic_compression_error b α C A k N hα hC hN
    (finiteExtractionKernelMultiplier F hF A hbound N)
    (finiteExtractionKernelMultiplier_opNorm_le F hF A hA hbound N) U hU
  have he : C^k*Real.sqrt C = C^(((k+1:ℕ):ℝ)-1/2) := by
    have hr : (((k+1:ℕ):ℝ)-1/2) = (k:ℝ)+1/2 := by push_cast; ring
    rw [hr,Real.rpow_add_of_nonneg hC (Nat.cast_nonneg _) (by norm_num),
      Real.rpow_natCast,←Real.sqrt_eq_rpow]
  have hc : 2*Real.sqrt ((k+1:ℕ):ℝ)*C^k*Real.sqrt C =
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2) := by rw [mul_assoc,he]
  dsimp only at h ⊢
  rw [finiteCutoffExtraction_electron_distinct_quadratic_identity α A k N F hF hA hbound _ hU]
  simpa only [hc,Complex.sub_re] using h

end Spatial.Analysis

end
end
