import StrongCoupling.Spatial.Energy.EnergyWindowBounds

/-!
# Weighted Physical Field Bounds
-/

section

/-! Physical mixed estimates for the singular weighted fields. The finite
cutoff estimates are passed to the verified form limit without postulating
an infinite-cutoff H¹ divergence field. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
private theorem operator_diagonal_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {I : Type*} {l : Filter I} {F : I → (E →L[ℂ] E)} {f : E →L[ℂ] E}
    (h : Tendsto F l (𝓝 f)) (u : E) :
    Tendsto (fun i => ⟪u,F i u⟫_ℂ) l (𝓝 ⟪u,f u⟫_ℂ) := by
  have hc : Continuous (fun A : E →L[ℂ] E => ⟪u,A u⟫_ℂ) :=
    continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ E u).continuous
  exact (hc.tendsto f).comp h

private theorem form_diagonal_tendsto_of_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Type*} {l : Filter I} {F : I → BoundedForm E} {f : BoundedForm E}
    (h : Tendsto (fun i => ‖F i-f‖) l (𝓝 0)) (u : E) :
    Tendsto (fun i => F i u u) l (𝓝 (f u u)) :=
  mixed_form_tendsto h tendsto_const_nhds tendsto_const_nhds

private theorem scalar_physical_field_bound (z w : ℂ) (lo hi C r N K A : ℝ)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hr : 0 ≤ r) (hN : 0 ≤ N) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hC : hi+lo ≤ C) (ht : ‖z-w‖ ≤ hi*r*N*K) (hl : ‖w‖ ≤ lo*r*N*A) :
    ‖z‖ ≤ C*r*N*(K+A) := by
  have ht0 : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
    calc
      _ = ‖(z-w)+w‖ := congrArg norm (sub_add_cancel z w).symm
      _ ≤ _ := norm_add_le _ _
  have h1 := mul_nonneg hhi (mul_nonneg hr (mul_nonneg hN hA))
  have h2 := mul_nonneg hlo (mul_nonneg hr (mul_nonneg hN hK))
  have h3 := mul_le_mul_of_nonneg_right hC (mul_nonneg hr (mul_nonneg hN (add_nonneg hK hA)))
  nlinarith

def weightedPhysicalFieldConstant (c : ℝ) : ℝ :=
  1+(6*Real.sqrt (14*unitBallVolume)+2*Real.sqrt (42*unitBallVolume)+Real.sqrt (7*unitBallVolume))*|c|

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem weightedFullAlphaAnnihilationForm_mixed_band_bound
    (α : ℝ) (hα : 1 ≤ α) (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M)
    (s t : AlphaFullFormDomain α) :
    ‖weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) s t‖ ≤
      3*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*
        (‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα s))‖*
            (α⁻¹*‖alphaFullNumberMap α hα t‖)+
          (α⁻¹*‖alphaFullNumberMap α hα s‖)*
            ‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα t))‖) := by
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have h := weightedFullAnnihilationForm_mixed_band_bound m hm hr hb hp c L M hL hLM
    (alphaFullToFreeForm α hα s) (alphaFullToFreeForm α hα t)
  rw [weightedFullAlphaAnnihilationForm_transport,norm_mul,Complex.norm_real,Real.norm_of_nonneg hi]
  calc
    _ ≤ α⁻¹*(3*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*
        (‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα s))‖*
            ‖alphaFullNumberMap α hα t‖+
          ‖alphaFullNumberMap α hα s‖*
            ‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα t))‖)) :=
      mul_le_mul_of_nonneg_left h hi
    _ = _ := by ring

/-- The physical diagonal tail, retaining D0 and the exact original
(N+1)half graph norm separately, uniformly in the removed upper cutoff. -/
theorem weightedFullSingularAnnihilationForm_physical_tail
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c u u -
      weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
        (physicalInverseNormCutoffSmearing c L hL) u u‖ ≤
      6*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*
        (α⁻¹*‖alphaFullNumberMap α hα u‖)*
        ‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα u))‖ := by
  let B : PositiveCutoff → BoundedForm (AlphaFullFormDomain α) := fun ℓ =>
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
  let b := weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c
  have hv : Tendsto (fun ℓ => B ℓ u u) atTop (𝓝 (b u u)) := by
    change Tendsto (fun ℓ : PositiveCutoff => ⟪u,weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ u⟫_ℂ)
      atTop (𝓝 ⟪u,weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c u⟫_ℂ)
    with_reducible exact (operator_diagonal_tendsto (E := AlphaFullFormDomain α)
      (weightedFullAlphaSingularAnnihilationOperator_tendsto m hm hr hb hp α hα c) u)
  have hl := ((hv.sub (tendsto_const_nhds (x := B ⟨L,hL⟩ u u))).norm)
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (⟨L,hL⟩ : PositiveCutoff)] with ℓ hℓ
  have he : B ℓ u u - B ⟨L,hL⟩ u u =
      weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
        (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property-physicalInverseNormCutoffSmearing c L hL) u u := by
    exact (congrArg (fun f : BoundedForm (AlphaFullFormDomain α) => f u u)
      (weightedFullAlphaAnnihilationForm_sub m hm hr hb hp α hα _ _)).symm
  have h := weightedFullAlphaAnnihilationForm_mixed_band_bound m hm hr hb hp α hα c L ℓ.val hL hℓ u u
  calc
    _ = ‖weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
        (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property-physicalInverseNormCutoffSmearing c L hL) u u‖ :=
      congrArg norm he
    _ ≤ _ := by nlinarith only [h]

variable {J : Type*}

def alphaFiberMomentumNorm (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : AlphaMomentumNumberGraph b α) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ‖phononMomentum b j (alphaFiberMomentumInput b α u j)‖^2)

theorem weightedFiberAnnihilationForm_physical_band
    (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (α : ℝ) (hα : 1 ≤ α) (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M)
    (s t : AlphaMomentumNumberGraph b α) :
    ‖weightedFiberAnnihilationForm m hm hr hb hp b α hα
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) s t‖ ≤
      r*(Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt L)*
        (alphaFiberMomentumNorm b α s*(α⁻¹*‖alphaFiberNumberMap b α hα t‖)+
          (α⁻¹*‖alphaFiberNumberMap b α hα s‖)*alphaFiberMomentumNorm b α t) := by
  let C := Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt L
  let ns := alphaFiberNumberMap b α hα s
  let nt := alphaFiberNumberMap b α hα t
  have hs (j : Fin 3) : numberDomainEmbedding (1/2) (by norm_num) ns ∈ (phononMomentum b j).domain := by
    change numberDomainEmbedding (1/2) (by norm_num) (alphaFiberNumberLinear b α (by linarith) s) ∈ _
    rw [alphaFiberNumberLinear_embedding]
    exact (alphaFiberMomentumInput b α s j).property
  have ht (j : Fin 3) : numberDomainEmbedding (1/2) (by norm_num) nt ∈ (phononMomentum b j).domain := by
    change numberDomainEmbedding (1/2) (by norm_num) (alphaFiberNumberLinear b α (by linarith) t) ∈ _
    rw [alphaFiberNumberLinear_embedding]
    exact (alphaFiberMomentumInput b α t j).property
  let Ps := Real.sqrt (∑ j : Fin 3, ‖phononMomentum b j (alphaFiberMomentumInput b α s j)‖^2)
  let Pt := Real.sqrt (∑ j : Fin 3, ‖phononMomentum b j (alphaFiberMomentumInput b α t j)‖^2)
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have h := weightedCutoffInteraction_tail_bound m hm hr hb hp b hinv c L M hL hLM ns nt hs ht
  have heS : numberDomainEmbedding (1/2) (by norm_num) ns = alphaFiberAmbient b α s :=
    alphaFiberNumberLinear_embedding b α (by linarith) s
  have heT : numberDomainEmbedding (1/2) (by norm_num) nt = alphaFiberAmbient b α t :=
    alphaFiberNumberLinear_embedding b α (by linarith) t
  have hPseq (j : Fin 3) :
      (⟨numberDomainEmbedding (1/2) (by norm_num) ns,hs j⟩ : (phononMomentum b j).domain) =
        alphaFiberMomentumInput b α s j := Subtype.ext heS
  have hPteq (j : Fin 3) :
      (⟨numberDomainEmbedding (1/2) (by norm_num) nt,ht j⟩ : (phononMomentum b j).domain) =
        alphaFiberMomentumInput b α t j := Subtype.ext heT
  simp_rw [hPseq,hPteq] at h
  rw [heS] at h
  change ‖⟪alphaFiberAmbient b α s,configurationWeightedAnnihilationHalfMap m hm hr hb hp
    (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) nt⟫_ℂ‖ ≤
      r*C*(Ps*‖nt‖+‖ns‖*Pt) at h
  change ‖_‖ ≤ r*C*(Ps*(α⁻¹*‖nt‖)+(α⁻¹*‖ns‖)*Pt)
  rw [weightedFiberAnnihilationForm_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg hi]
  calc
    _ ≤ α⁻¹*(r*C*(Ps*‖nt‖+‖ns‖*Pt)) := mul_le_mul_of_nonneg_left h hi
    _ = _ := by ring

theorem weightedFiberSingularAnnihilationForm_physical_tail
    (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : AlphaMomentumNumberGraph b α) :
    ‖weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u -
      weightedFiberAnnihilationForm m hm hr hb hp b α hα
        (physicalInverseNormCutoffSmearing c L hL) u u‖ ≤
      2*r*(Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt L)*
        (α⁻¹*‖alphaFiberNumberMap b α hα u‖)*alphaFiberMomentumNorm b α u := by
  let B : PositiveCutoff → BoundedForm (AlphaMomentumNumberGraph b α) :=
    weightedFiberCutoffForm m hm hr hb hp b α hα c
  let f := weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c
  have hco : Tendsto (fun ℓ : PositiveCutoff => ℓ.val) atTop atTop := by
    change Filter.map (fun ℓ : Set.Ioi (0:ℝ) => (ℓ : ℝ)) atTop ≤ atTop
    rw [map_val_Ioi_atTop]
  have herr : Tendsto (weightedFiberCutoffError r c) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  have hn : Tendsto (fun ℓ => ‖B ℓ-f‖) atTop (𝓝 0) :=
    squeeze_zero (fun ℓ => ContinuousLinearMap.opNorm_nonneg (B ℓ-f)) (fun ℓ =>
      weightedFiberSingularAnnihilationForm_error m hm hr hb hp b hinv α hα c
        ℓ.val ℓ.property ℓ le_rfl) (herr.comp hco)
  have hv : Tendsto (fun ℓ => B ℓ u u) atTop (𝓝 (f u u)) := by
    with_reducible exact (form_diagonal_tendsto_of_norm (E := AlphaMomentumNumberGraph b α) hn u)
  have ht := (hv.sub (tendsto_const_nhds (x := B ⟨L,hL⟩ u u))).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (⟨L,hL⟩ : PositiveCutoff)] with ℓ hℓ
  have he : B ℓ u u - B ⟨L,hL⟩ u u =
      weightedFiberAnnihilationForm m hm hr hb hp b α hα
        (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property-physicalInverseNormCutoffSmearing c L hL) u u := by
    exact (congrArg (fun f : BoundedForm (AlphaMomentumNumberGraph b α) => f u u)
      (weightedFiberAnnihilationForm_sub m hm hr hb hp b α hα _ _)).symm
  have h := weightedFiberAnnihilationForm_physical_band m hm hr hb hp b hinv α hα c L ℓ.val hL hℓ u u
  calc
    _ = ‖weightedFiberAnnihilationForm m hm hr hb hp b α hα
        (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property-physicalInverseNormCutoffSmearing c L hL) u u‖ :=
      congrArg norm he
    _ ≤ _ := by nlinarith only [h]

theorem weightedFullAlphaAnnihilationForm_physical_low
    (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g u u‖ ≤
      (‖g‖*r)*(α⁻¹*‖alphaFullNumberMap α hα u‖)*‖alphaFullPhysicalInclusion α u‖ := by
  rw [weightedFullAlphaAnnihilationForm_apply,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α))]
  have ha : ‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g (alphaFullNumberMap α hα u)‖ ≤
      (‖g‖*r)*‖alphaFullNumberMap α hα u‖ :=
    ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (configurationWeightedTranslatedAnnihilation_norm m hm hr hb hp g) (norm_nonneg _))
  calc
    _ ≤ α⁻¹*(‖alphaFullPhysicalInclusion α u‖*((‖g‖*r)*‖alphaFullNumberMap α hα u‖)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (inv_nonneg.mpr (by linarith))
    _ = (‖g‖*r)*‖alphaFullPhysicalInclusion α u‖*(α⁻¹*‖alphaFullNumberMap α hα u‖) := by ring
    _ = _ := by ring

theorem weightedFiberAnnihilationForm_physical_low
    {J : Type*} (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) (u : AlphaMomentumNumberGraph b α) :
    ‖weightedFiberAnnihilationForm m hm hr hb hp b α hα g u u‖ ≤
      (‖g‖*r)*(α⁻¹*‖alphaFiberNumberMap b α hα u‖)*‖alphaFiberAmbient b α u‖ := by
  rw [weightedFiberAnnihilationForm_apply,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α))]
  have ha : ‖configurationWeightedAnnihilationHalfMap m hm hr hb hp g (alphaFiberNumberMap b α hα u)‖ ≤
      (‖g‖*r)*‖alphaFiberNumberMap b α hα u‖ :=
    ((configurationWeightedAnnihilationHalfMap m hm hr hb hp g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (configurationWeightedAnnihilationHalfMap_norm m hm hr hb hp g) (norm_nonneg _))
  calc
    _ ≤ α⁻¹*(‖alphaFiberAmbient b α u‖*((‖g‖*r)*‖alphaFiberNumberMap b α hα u‖)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (inv_nonneg.mpr (by linarith))
    _ = (‖g‖*r)*‖alphaFiberAmbient b α u‖*(α⁻¹*‖alphaFiberNumberMap b α hα u‖) := by ring
    _ = _ := by ring

theorem weightedFullSingularAnnihilationForm_physical_bound
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c u u‖ ≤
      weightedPhysicalFieldConstant c*r*(α⁻¹*‖alphaFullNumberMap α hα u‖)*
        (‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα u))‖+
          ‖alphaFullPhysicalInclusion α u‖) := by
  let z := weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c u u
  let g := physicalInverseNormCutoffSmearing c 1 (by norm_num)
  let w := weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g u u
  let N := α⁻¹*‖alphaFullNumberMap α hα u‖
  let K := ‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα u))‖
  let A := ‖alphaFullPhysicalInclusion α u‖
  let lo := Real.sqrt (7*unitBallVolume)*|c|
  let hi := 6*Real.sqrt (14*unitBallVolume)*|c|
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlo : 0 ≤ lo := by dsimp [lo]; positivity
  have hhi : 0 ≤ hi := by dsimp [hi]; positivity
  have hC : hi+lo ≤ weightedPhysicalFieldConstant c := by
    have h : 0 ≤ 1+2*Real.sqrt (42*unitBallVolume)*|c| := by positivity
    dsimp [hi,lo,weightedPhysicalFieldConstant]
    nlinarith only [h]
  have hg : ‖g‖ ≤ lo := by
    simpa only [Real.sqrt_one,mul_one] using physicalInverseNormCutoffSmearing_norm c 1 (by norm_num)
  have ht : ‖z-w‖ ≤ hi*r*N*K := by
    have h := weightedFullSingularAnnihilationForm_physical_tail m hm hr hb hp α hα c 1 (by norm_num) u
    calc
      _ ≤ 6*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt 1)*N*K := h
      _ = _ := by dsimp [hi]; rw [Real.sqrt_one,div_one]; ring
  have hl : ‖w‖ ≤ lo*r*N*A := by
    calc
      _ ≤ (‖g‖*r)*N*A := weightedFullAlphaAnnihilationForm_physical_low m hm hr hb hp α hα g u
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hr) hN) hA
  change ‖z‖ ≤ weightedPhysicalFieldConstant c*r*N*(K+A)
  exact scalar_physical_field_bound z w lo hi _ r N K A hlo hhi hr hN hK hA hC ht hl

theorem weightedFiberSingularAnnihilationForm_physical_bound
    (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaMomentumNumberGraph b α) :
    ‖weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u‖ ≤
      weightedPhysicalFieldConstant c*r*(α⁻¹*‖alphaFiberNumberMap b α hα u‖)*
        (alphaFiberMomentumNorm b α u+
          ‖alphaFiberAmbient b α u‖) := by
  let z := weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u
  let g := physicalInverseNormCutoffSmearing c 1 (by norm_num)
  let w := weightedFiberAnnihilationForm m hm hr hb hp b α hα g u u
  let N := α⁻¹*‖alphaFiberNumberMap b α hα u‖
  let K := alphaFiberMomentumNorm b α u
  let A := ‖alphaFiberAmbient b α u‖
  let lo := Real.sqrt (7*unitBallVolume)*|c|
  let hi := 2*Real.sqrt (42*unitBallVolume)*|c|
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hK : 0 ≤ K := by dsimp [K,alphaFiberMomentumNorm]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlo : 0 ≤ lo := by dsimp [lo]; positivity
  have hhi : 0 ≤ hi := by dsimp [hi]; positivity
  have hC : hi+lo ≤ weightedPhysicalFieldConstant c := by
    have h : 0 ≤ 1+6*Real.sqrt (14*unitBallVolume)*|c| := by positivity
    dsimp [hi,lo,weightedPhysicalFieldConstant]
    nlinarith only [h]
  have hg : ‖g‖ ≤ lo := by
    simpa only [Real.sqrt_one,mul_one] using physicalInverseNormCutoffSmearing_norm c 1 (by norm_num)
  have ht : ‖z-w‖ ≤ hi*r*N*K := by
    have h := weightedFiberSingularAnnihilationForm_physical_tail m hm hr hb hp b hinv α hα c 1 (by norm_num) u
    calc
      _ ≤ 2*r*(Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt 1)*N*K := h
      _ = _ := by dsimp [hi]; rw [Real.sqrt_one,div_one]; ring
  have hl : ‖w‖ ≤ lo*r*N*A := by
    calc
      _ ≤ (‖g‖*r)*N*A := weightedFiberAnnihilationForm_physical_low m hm hr hb hp b α hα g u
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hr) hN) hA
  change ‖z‖ ≤ weightedPhysicalFieldConstant c*r*N*(K+A)
  exact scalar_physical_field_bound z w lo hi _ r N K A hlo hhi hr hN hK hA hC ht hl

end Spatial.Bosons

end
end
