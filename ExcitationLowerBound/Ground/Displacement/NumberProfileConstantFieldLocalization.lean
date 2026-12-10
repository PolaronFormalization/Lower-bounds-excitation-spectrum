import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Ground.Displacement.NumberProfileMultiplier
import ExcitationLowerBound.Ground.Displacement.PekarResidualElectronGap
import ExcitationLowerBound.Ground.Preparation.NumberHalfGraphNorm
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm

/-!
# Number Profile Constant Field Localization
-/

section

noncomputable section
open scoped ENNReal NNReal
namespace Spatial.Bosons
variable (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ)

/-- Actual bounded number-profile action in the existing complete E_N graph. -/
def numberProfileNumberInput (u : PhononNumberFormGraph) : PhononNumberFormGraph :=
  ⟨numberProfileMultiplier χ hχ M (numberDomainEmbedding (1/2) (by norm_num) u),by
    rw [numberDomainEmbedding_apply]
    exact (numberProfileMultiplier_scalarDiagonal χ hχ M (fun n => ((n:ℝ)+1)^(1/2:ℝ))
      (show (shiftedNumberPower Sector (1/2)).domain from u)).choose⟩

theorem numberProfileNumberInput_embedding (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (numberProfileNumberInput χ hχ M u)=
      numberProfileMultiplier χ hχ M (numberDomainEmbedding (1/2) (by norm_num) u) := by
  rw [numberDomainEmbedding_apply]
  rfl

/-- The cutoff preserves the original E_N norm with constant one. -/
theorem numberProfileNumberInput_norm (u : PhononNumberFormGraph) :
    ‖numberProfileNumberInput χ hχ M u‖ ≤ ‖u‖ := by
  rw [Spatial.HilbertSpace.weightedDomain_norm,Spatial.HilbertSpace.weightedDomain_norm]
  change ‖shiftedNumberPower Sector (1/2)
    (show (shiftedNumberPower Sector (1/2)).domain from numberProfileNumberInput χ hχ M u)‖ ≤
    ‖shiftedNumberPower Sector (1/2) (show (shiftedNumberPower Sector (1/2)).domain from u)‖
  apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
  intro n
  rw [shiftedNumberPower_apply,shiftedNumberPower_apply]
  change ‖((((n:ℝ)+1)^(1/2:ℝ):ℝ):ℂ) •
    numberProfileMultiplier χ hχ M (numberDomainEmbedding (1/2) (by norm_num) u) n‖ ≤ _
  rw [numberProfileMultiplier_sector,smul_comm]
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_right (hχ ((n:ℝ)/M))
    (norm_nonneg (((((n:ℝ)+1)^(1/2:ℝ):ℝ):ℂ) •
      numberDomainEmbedding (1/2) (by norm_num) u n))
  exact h.trans_eq (by rw [one_mul,numberDomainEmbedding_apply]; rfl)

/-- Exact neighboring coefficient estimate on the original sector index. -/
theorem numberProfile_neighbor_bound (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hM : 1 ≤ M) (n : ℕ) :
    |χ (((n:ℝ)+1)/M)-χ ((n:ℝ)/M)| ≤ (L:ℝ)/M := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h := hL.dist_le_mul (((n:ℝ)+1)/M) ((n:ℝ)/M)
  rw [Real.dist_eq,Real.dist_eq] at h
  have he : ((n:ℝ)+1)/M-(n:ℝ)/M=M⁻¹ := by field_simp; ring
  rw [he,abs_of_pos (inv_pos.mpr hp)] at h
  exact h.trans_eq (by rw [div_eq_mul_inv])

end Spatial.Bosons

end
end

section

noncomputable section
open scoped ENNReal NNReal
namespace Spatial.Bosons
open Spatial.Analysis
variable (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ)

theorem numberProfile_annihilation_commutator_sector (g : OneBoson)
    (u : PhononNumberFormGraph) (n : ℕ) :
    (ordinaryAnnihilationHalfMap g (numberProfileNumberInput χ hχ M u)-
      numberProfileMultiplier χ hχ M (ordinaryAnnihilationHalfMap g u)) n =
      ((χ (((n:ℝ)+1)/M)-χ ((n:ℝ)/M) : ℝ) : ℂ) • ordinaryAnnihilationHalfMap g u n := by
  rw [lp.coeFn_sub,Pi.sub_apply,numberProfileMultiplier_sector,
    ordinaryAnnihilationHalfMap_apply,ordinaryAnnihilation_apply,
    ordinaryAnnihilationHalfMap_apply,ordinaryAnnihilation_apply]
  change sectorAnnihilation ordinarySectorKernel (ordinaryKernel g) n
      (numberDomainEmbedding (1/2) (by norm_num) (numberProfileNumberInput χ hχ M u) (n+1))-
    (χ ((n:ℝ)/M):ℂ) • sectorAnnihilation ordinarySectorKernel (ordinaryKernel g) n
      (numberDomainEmbedding (1/2) (by norm_num) u (n+1)) = _
  rw [numberProfileNumberInput_embedding,numberProfileMultiplier_sector,map_smul]
  simp only [Nat.cast_add,Nat.cast_one,Complex.ofReal_sub,sub_smul]
  rfl

/-- The native creator commutator has no vacuum contribution. -/
theorem numberProfile_creation_commutator_zero (g : OneBoson) (u : PhononNumberFormGraph) :
    (ordinaryCreationHalfMap g (numberProfileNumberInput χ hχ M u)-
      numberProfileMultiplier χ hχ M (ordinaryCreationHalfMap g u)) 0=0 := by
  rw [lp.coeFn_sub,Pi.sub_apply,numberProfileMultiplier_sector,
    ordinaryCreationHalfMap_apply,ordinaryCreation_zero,
    ordinaryCreationHalfMap_apply,ordinaryCreation_zero,smul_zero,sub_zero]

theorem numberProfile_creation_commutator_succ (g : OneBoson)
    (u : PhononNumberFormGraph) (n : ℕ) :
    (ordinaryCreationHalfMap g (numberProfileNumberInput χ hχ M u)-
      numberProfileMultiplier χ hχ M (ordinaryCreationHalfMap g u)) (n+1) =
      ((χ ((n:ℝ)/M)-χ (((n:ℝ)+1)/M) : ℝ) : ℂ) • ordinaryCreationHalfMap g u (n+1) := by
  rw [lp.coeFn_sub,Pi.sub_apply,numberProfileMultiplier_sector,
    ordinaryCreationHalfMap_apply,ordinaryCreation_succ,
    ordinaryCreationHalfMap_apply,ordinaryCreation_succ]
  change sectorCreation ordinarySectorKernel (ordinaryKernel g) n
      (numberDomainEmbedding (1/2) (by norm_num) (numberProfileNumberInput χ hχ M u) n)-
    (χ (((n+1:ℕ):ℝ)/M):ℂ) • sectorCreation ordinarySectorKernel (ordinaryKernel g) n
      (numberDomainEmbedding (1/2) (by norm_num) u n) = _
  rw [numberProfileNumberInput_embedding,numberProfileMultiplier_sector,map_smul]
  simp only [Nat.cast_add,Nat.cast_one,Complex.ofReal_sub,sub_smul]
  rfl

/-- Annihilation commutator bound on the actual complete original E_N graph. -/
theorem numberProfile_annihilation_commutator_bound (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hM : 1 ≤ M) (g : OneBoson) (u : PhononNumberFormGraph) :
    ‖ordinaryAnnihilationHalfMap g (numberProfileNumberInput χ hχ M u)-
      numberProfileMultiplier χ hχ M (ordinaryAnnihilationHalfMap g u)‖ ≤
      ((L:ℝ)/M)*‖g‖*‖u‖ := by
  have hs : 0 ≤ (L:ℝ)/M := div_nonneg L.coe_nonneg (by linarith)
  have hdom : ‖ordinaryAnnihilationHalfMap g (numberProfileNumberInput χ hχ M u)-
      numberProfileMultiplier χ hχ M (ordinaryAnnihilationHalfMap g u)‖ ≤
      ‖(((L:ℝ)/M : ℝ):ℂ) • ordinaryAnnihilationHalfMap g u‖ := by
    apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
    intro n
    rw [numberProfile_annihilation_commutator_sector]
    change ‖(_ : ℂ) • _‖ ≤ ‖(((L:ℝ)/M : ℝ):ℂ) • ordinaryAnnihilationHalfMap g u n‖
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_right (numberProfile_neighbor_bound χ M L hL hM n) (norm_nonneg _)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs] at hdom
  have hA := ordinaryAnnihilationHalfLinear_norm g u
  exact hdom.trans ((mul_le_mul_of_nonneg_left hA hs).trans_eq (by ring))

end Spatial.Bosons

end
end

section

noncomputable section
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal neighboring-sector localization defect in the source. -/
def numberProfilePartitionDefect (χ η : ℝ → ℝ) (M : ℝ) (n : ℕ) : ℝ :=
  χ ((n:ℝ)/M)*χ (((n:ℝ)+1)/M)+η ((n:ℝ)/M)*η (((n:ℝ)+1)/M)-1

theorem numberProfilePartitionDefect_identity (χ η : ℝ → ℝ)
    (hpart : ∀ t, χ t^2+η t^2=1) (M : ℝ) (n : ℕ) :
    numberProfilePartitionDefect χ η M n =
      -((χ (((n:ℝ)+1)/M)-χ ((n:ℝ)/M))^2+
        (η (((n:ℝ)+1)/M)-η ((n:ℝ)/M))^2)/2 := by
  have h := configuration_partition_defect_identity _ _ _ _
    (hpart ((n:ℝ)/M)) (hpart (((n:ℝ)+1)/M))
  unfold numberProfilePartitionDefect
  linarith only [h]

theorem numberProfilePartitionDefect_bound (χ η : ℝ → ℝ)
    (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
    (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η) (M : ℝ) (hM : 1 ≤ M) (n : ℕ) :
    |numberProfilePartitionDefect χ η M n| ≤ ((Lχ:ℝ)^2+(Lη:ℝ)^2)/(2*M^2) := by
  have h := configuration_partition_defect_bound _ _ _ _
    (((Lχ:ℝ)^2+(Lη:ℝ)^2)/M^2) (hpart ((n:ℝ)/M)) (hpart (((n:ℝ)+1)/M))
  have hx := numberProfile_neighbor_bound χ M Lχ hLχ hM n
  have hy := numberProfile_neighbor_bound η M Lη hLη hM n
  have hxs := (sq_le_sq₀ (abs_nonneg _) (div_nonneg Lχ.coe_nonneg (by linarith : 0 ≤ M))).mpr hx
  have hys := (sq_le_sq₀ (abs_nonneg _) (div_nonneg Lη.coe_nonneg (by linarith : 0 ≤ M))).mpr hy
  have hinc : |χ (((n:ℝ)+1)/M)-χ ((n:ℝ)/M)|^2+
      |η (((n:ℝ)+1)/M)-η ((n:ℝ)/M)|^2 ≤ ((Lχ:ℝ)^2+(Lη:ℝ)^2)/M^2 :=
    (add_le_add hxs hys).trans_eq (by ring)
  exact (h hinc).trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace ENNReal NNReal
namespace Spatial.Bosons
open Spatial.Analysis

/-- Exact self-adjoint pairing of the original real number profile. -/
theorem numberProfileMultiplier_pairing (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ)
    (u v : BosonicFockSpace) :
    inner ℂ (numberProfileMultiplier χ hχ M u) v=
      inner ℂ u (numberProfileMultiplier χ hχ M v) := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [numberProfileMultiplier_sector,numberProfileMultiplier_sector,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]

/-- Literal source neighboring defect for the sum of the two native
annihilation pairings, on the original complete number graph. -/
theorem numberProfile_annihilation_localization_bound
    (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
    (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η) (M : ℝ) (hM : 1 ≤ M)
    (g : OneBoson) (u : PhononNumberFormGraph) :
    ‖inner ℂ (numberProfileMultiplier χ hχ M (numberDomainEmbedding (1/2) (by norm_num) u))
        (ordinaryAnnihilationHalfMap g (numberProfileNumberInput χ hχ M u))+
      inner ℂ (numberProfileMultiplier η hη M (numberDomainEmbedding (1/2) (by norm_num) u))
        (ordinaryAnnihilationHalfMap g (numberProfileNumberInput η hη M u))-
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u) (ordinaryAnnihilationHalfMap g u)‖ ≤
      (((Lχ:ℝ)^2+(Lη:ℝ)^2)/(2*M^2))*‖g‖*
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖*‖u‖ := by
  let X := numberProfileMultiplier χ hχ M
  let Y := numberProfileMultiplier η hη M
  let a := ordinaryAnnihilationHalfMap g
  let Z := X (a (numberProfileNumberInput χ hχ M u))+
    Y (a (numberProfileNumberInput η hη M u))-a u
  let r := ((Lχ:ℝ)^2+(Lη:ℝ)^2)/(2*M^2)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hz (n : ℕ) : Z n=(numberProfilePartitionDefect χ η M n:ℂ) • a u n := by
    change (X (a (numberProfileNumberInput χ hχ M u))) n+
      (Y (a (numberProfileNumberInput η hη M u))) n-a u n=_
    rw [numberProfileMultiplier_sector,numberProfileMultiplier_sector]
    have hx := numberProfile_annihilation_commutator_sector χ hχ M g u n
    have hy := numberProfile_annihilation_commutator_sector η hη M g u n
    rw [lp.coeFn_sub,Pi.sub_apply,numberProfileMultiplier_sector] at hx hy
    have hx' := eq_add_of_sub_eq hx
    have hy' := eq_add_of_sub_eq hy
    change a (numberProfileNumberInput χ hχ M u) n=_ at hx'
    change a (numberProfileNumberInput η hη M u) n=_ at hy'
    rw [hx',hy']
    simp only [numberProfilePartitionDefect,Complex.ofReal_sub,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_one,smul_smul,← add_smul]
    module
  have hn : ‖Z‖ ≤ r*‖a u‖ := by
    have h : ‖Z‖ ≤ ‖((r:ℂ) • a u)‖ := by
      apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
      intro n
      rw [hz]
      change ‖(_ : ℂ) • _‖ ≤ ‖(r:ℂ) • a u n‖
      rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_right
        (numberProfilePartitionDefect_bound χ η hpart Lχ Lη hLχ hLη M hM n) (norm_nonneg _)
    simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr] using h
  rw [numberProfileMultiplier_pairing,numberProfileMultiplier_pairing,← inner_add_right,← inner_sub_right]
  have hA := ordinaryAnnihilationHalfLinear_norm g u
  have hh := (norm_inner_le_norm (𝕜 := ℂ) (numberDomainEmbedding (1/2) (by norm_num) u) Z).trans
    (mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hA hr)) (norm_nonneg _))
  exact hh.trans_eq (by ring)

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Cauchy--Schwarz for norms of two actual Hilbert-valued L2 classes. -/
theorem integral_L2_norm_mul_norm_le {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {μ : Measure X} (u : Lp E 2 μ) (v : Lp F 2 μ) :
    (∫ x, ‖u x‖*‖v x‖ ∂μ) ≤ ‖u‖*‖v‖ := by
  have hu : MemLp (fun x => ‖u x‖) (ENNReal.ofReal (2:ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp u).norm
  have hv : MemLp (fun x => ‖v x‖) (ENNReal.ofReal (2:ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp v).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun x => norm_nonneg (u x))) (ae_of_all _ (fun x => norm_nonneg (v x))) hu hv
  simp only [Real.rpow_two] at h
  rw [← l2_norm_sq (𝕜 := ℂ) u,← l2_norm_sq (𝕜 := ℂ) v,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual original number disintegration under the native number cutoff. -/
theorem unshiftedNumberGraphFamily_numberProfile_ae
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ) (u : FreeFormDomain) :
    unshiftedNumberGraphFamily (numberProfileFormInput χ hχ M u) =ᵐ[volume]
      fun x => numberProfileNumberInput χ hχ M (unshiftedNumberGraphFamily u x) := by
  filter_upwards [unshiftedNumberGraphFamily_embedding_ae (numberProfileFormInput χ hχ M u),
    unshiftedNumberGraphFamily_embedding_ae u,
    amplify_ae volume (numberProfileMultiplier χ hχ M) u.val] with x hx hu hm
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (unshiftedNumberGraphFamily (numberProfileFormInput χ hχ M u) x)=
      numberDomainEmbedding (1/2) (by norm_num)
        (numberProfileNumberInput χ hχ M (unshiftedNumberGraphFamily u x)) := by
    rw [hx,numberProfileNumberInput_embedding,hu]
    exact hm
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  exact he

/-- Constant-field part of the original shifted localization error, with
the source quadratic neighboring defect and original correlated states. -/
theorem numberProfile_constantAnnihilation_localization_bound
    (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
    (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η) (M : ℝ) (hM : 1 ≤ M)
    (g : OneBoson) (u : FreeFormDomain) :
    let X := numberProfileFormInput χ hχ M u
    let Y := numberProfileFormInput η hη M u
    ‖inner ℂ X.val ((ordinaryAnnihilationHalfMap g).compLpL 2 volume (unshiftedNumberGraphFamily X))+
      inner ℂ Y.val ((ordinaryAnnihilationHalfMap g).compLpL 2 volume (unshiftedNumberGraphFamily Y))-
      inner ℂ u.val ((ordinaryAnnihilationHalfMap g).compLpL 2 volume (unshiftedNumberGraphFamily u))‖ ≤
      (((Lχ:ℝ)^2+(Lη:ℝ)^2)/(2*M^2))*‖g‖*‖u.val‖*‖freeFormNumberMap u‖ := by
  let X := numberProfileFormInput χ hχ M u
  let Y := numberProfileFormInput η hη M u
  let G := unshiftedNumberGraphFamily u
  let a := ordinaryAnnihilationHalfMap g
  let r := ((Lχ:ℝ)^2+(Lη:ℝ)^2)/(2*M^2)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hIX := L2.integrable_inner (𝕜 := ℂ) X.val (a.compLpL 2 volume (unshiftedNumberGraphFamily X))
  have hIY := L2.integrable_inner (𝕜 := ℂ) Y.val (a.compLpL 2 volume (unshiftedNumberGraphFamily Y))
  have hIu := L2.integrable_inner (𝕜 := ℂ) u.val (a.compLpL 2 volume G)
  let F := fun x => inner ℂ (X.val x) ((a.compLpL 2 volume (unshiftedNumberGraphFamily X)) x)+
    inner ℂ (Y.val x) ((a.compLpL 2 volume (unshiftedNumberGraphFamily Y)) x)-
    inner ℂ (u.val x) ((a.compLpL 2 volume G) x)
  have hb : ∀ᵐ x ∂volume, ‖F x‖ ≤ (r*‖g‖)*(‖u.val x‖*‖G x‖) := by
    filter_upwards [amplify_ae volume (numberProfileMultiplier χ hχ M) u.val,
      amplify_ae volume (numberProfileMultiplier η hη M) u.val,
      unshiftedNumberGraphFamily_numberProfile_ae χ hχ M u,
      unshiftedNumberGraphFamily_numberProfile_ae η hη M u,
      unshiftedNumberGraphFamily_embedding_ae u,
      a.coeFn_compLpL (unshiftedNumberGraphFamily X),a.coeFn_compLpL (unshiftedNumberGraphFamily Y),
      a.coeFn_compLpL G] with x hx hy hGX hGY hu hax hay hau
    change ‖inner ℂ (X.val x) _+inner ℂ (Y.val x) _-inner ℂ (u.val x) _‖ ≤ _
    rw [hax,hay,hau]
    change ‖inner ℂ ((amplify volume (numberProfileMultiplier χ hχ M) u.val) x) _+
      inner ℂ ((amplify volume (numberProfileMultiplier η hη M) u.val) x) _-
      inner ℂ (u.val x) _‖ ≤ _
    rw [hx,hy,hGX,hGY,← hu]
    exact (numberProfile_annihilation_localization_bound χ η hχ hη hpart Lχ Lη hLχ hLη M hM g (G x)).trans_eq (by ring)
  have heq : (∫ x, F x)=
      inner ℂ X.val (a.compLpL 2 volume (unshiftedNumberGraphFamily X))+
      inner ℂ Y.val (a.compLpL 2 volume (unshiftedNumberGraphFamily Y))-
      inner ℂ u.val (a.compLpL 2 volume G) := by
    rw [L2.inner_def,L2.inner_def,L2.inner_def]
    exact (integral_sub (hIX.add hIY) hIu).trans
      (congrArg (fun z : ℂ => z-∫ x, inner ℂ (u.val x) ((a.compLpL 2 volume G) x))
        (integral_add hIX hIY))
  change ‖inner ℂ X.val (a.compLpL 2 volume (unshiftedNumberGraphFamily X))+
    inner ℂ Y.val (a.compLpL 2 volume (unshiftedNumberGraphFamily Y))-
    inner ℂ u.val (a.compLpL 2 volume G)‖ ≤ _
  rw [← heq]
  have hmajor := (((Lp.memLp u.val).norm).integrable_mul (Lp.memLp G).norm).const_mul (r*‖g‖)
  have hn := integral_L2_norm_mul_norm_le u.val G
  have he := unshiftedNumberGraphFamily_norm u
  calc
    _ ≤ ∫ x, (r*‖g‖)*(‖u.val x‖*‖G x‖) := norm_integral_le_of_norm_le hmajor hb
    _ = (r*‖g‖)*(∫ x, ‖u.val x‖*‖G x‖) := integral_const_mul _ _
    _ ≤ (r*‖g‖)*(‖u.val‖*‖G‖) := mul_le_mul_of_nonneg_left hn (mul_nonneg hr (norm_nonneg _))
    _ = _ := by rw [he]; ring

end Spatial.Analysis

end
end
