import StrongCoupling.Spatial.Analysis.MixedForms
import StrongCoupling.Spatial.Energy.FullSpaceMomentumProductCore
import StrongCoupling.Spatial.Operators.UniformFormLimit

/-!
# Weighted Fiber Cutoff Forms
-/

section

/-! Cutoff annihilation forms on the original complete alpha-weighted
momentum-number graph. The ambient Fock inclusion remains unchanged. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}

/-- Exact shifted number identity, used only for the source form norm. -/
theorem numberHalfGraphInput_norm_sq (u : (numberPower Sector (1/2)).domain) :
    ‖numberHalfGraphInput u‖^2 = ‖u.val‖^2 + ‖numberPower Sector (1/2) u‖^2 := by
  have h0 := (memℓp_two_iff_sq _).mp (lp.memℓp u.val)
  have hN := (memℓp_two_iff_sq _).mp (lp.memℓp (numberPower Sector (1/2) u))
  rw [Spatial.HilbertSpace.weightedDomain_norm]
  change ‖shiftedNumberPower Sector (1/2) (shiftedNumberInput Sector (1/2) (by norm_num) u)‖^2 = _
  rw [lp_norm_sq,lp_norm_sq,lp_norm_sq,← h0.tsum_add hN]
  apply tsum_congr
  intro n
  simp only [shiftedNumberPower_apply,numberPower_apply Sector (1/2) (by norm_num),
    norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1),
    Real.sq_sqrt (Nat.cast_nonneg n)]
  change ((n:ℝ)+1)*‖u.val n‖^2 = ‖u.val n‖^2+(n:ℝ)*‖u.val n‖^2
  ring

def alphaFiberAmbient (b : HilbertBasis J ℂ OneBoson) (α : ℝ) :
    AlphaMomentumNumberGraph b α →L[ℂ] BosonicFockSpace :=
  graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)

def alphaFiberInput (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : AlphaMomentumNumberGraph b α) : (alphaJointMomentumNumber b α).domain :=
  (graphDomainEquiv (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)).symm u

@[simp] theorem alphaFiberInput_val (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : AlphaMomentumNumberGraph b α) : (alphaFiberInput b α u).val = alphaFiberAmbient b α u := by
  have h := congrArg (alphaFiberAmbient b α)
    ((graphDomainEquiv (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)).apply_symm_apply u)
  exact h

def alphaFiberNumberInput (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : α ≠ 0)
    (u : AlphaMomentumNumberGraph b α) : (numberPower Sector (1/2)).domain :=
  ⟨alphaFiberAmbient b α u, by
    rw [← alphaFiberInput_val b α u]
    exact ((jointMomentumNumber_domain b _).mp
      ((alphaJointMomentumNumber_domain b α hα _).mp (alphaFiberInput b α u).property)).2⟩

def alphaFiberNumberLinear (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : α ≠ 0) :
    AlphaMomentumNumberGraph b α →ₗ[ℂ] PhononNumberFormGraph where
  toFun u := numberHalfGraphInput (alphaFiberNumberInput b α hα u)
  map_add' u v := Subtype.ext ((alphaFiberAmbient b α).map_add u v)
  map_smul' c u := Subtype.ext ((alphaFiberAmbient b α).map_smul c u)

@[simp] theorem alphaFiberNumberLinear_embedding (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : α ≠ 0) (u : AlphaMomentumNumberGraph b α) :
    numberDomainEmbedding (1/2) (by norm_num) (alphaFiberNumberLinear b α hα u) =
      alphaFiberAmbient b α u := numberHalfGraphInput_embedding _

theorem alphaFiberNumberLinear_scaled_bound (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : AlphaMomentumNumberGraph b α) :
    α⁻¹ * ‖alphaFiberNumberLinear b α (by linarith) u‖ ≤ ‖u‖ := by
  have ha : 0 < α := by linarith
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr ha.le
  have hi1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have hi2 : α⁻¹^2 ≤ 1 := by nlinarith
  have hsq := graphDomain_norm_sq (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type] at hsq
  simp only [Fintype.sum_unique] at hsq
  have hN : graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u (.inr ()) =
      ((α⁻¹ : ℝ) : ℂ) • numberPower Sector (1/2) (alphaFiberNumberInput b α ha.ne' u) := by
    have h := congrArg (fun v => graphAction (alphaJointMomentumNumber b α)
      (alphaJointMomentumNumber_closed b α) v (.inr ()))
      ((graphDomainEquiv (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)).apply_symm_apply u)
    change alphaJointMomentumNumber b α (alphaFiberInput b α u) (.inr ()) = _ at h
    rw [← h]
    rw [alphaJointMomentumNumber_apply]
    let v : (alphaNumberHalf α).domain := ⟨(alphaFiberInput b α u).val,
      (Submodule.mem_iInf _).mp (alphaFiberInput b α u).property (.inr ())⟩
    change alphaNumberHalf α v = _
    rw [alphaNumberHalf_action α ha.ne']
    congr 2
    exact Subtype.ext (alphaFiberInput_val b α u)
  rw [hN,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hsq
  have hn := numberHalfGraphInput_norm_sq (alphaFiberNumberInput b α ha.ne' u)
  change ‖alphaFiberNumberLinear b α ha.ne' u‖^2 =
    ‖alphaFiberAmbient b α u‖^2+‖numberPower Sector (1/2) (alphaFiberNumberInput b α ha.ne' u)‖^2 at hn
  have hsum : 0 ≤ ∑ j : Fin 3,
      ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u (.inl j)‖^2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hamb := mul_le_mul_of_nonneg_right hi2 (sq_nonneg ‖alphaFiberAmbient b α u‖)
  change ‖u‖^2 = ‖alphaFiberAmbient b α u‖^2+_ at hsq
  nlinarith [norm_nonneg u,norm_nonneg (alphaFiberNumberLinear b α ha.ne' u)]

theorem alphaFiberNumberLinear_bound (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : AlphaMomentumNumberGraph b α) :
    ‖alphaFiberNumberLinear b α (by linarith) u‖ ≤ α*‖u‖ := by
  have h := alphaFiberNumberLinear_scaled_bound b α hα u
  have ha : 0 < α := by linarith
  have hh := mul_le_mul_of_nonneg_left h ha.le
  simpa only [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] using hh

def alphaFiberNumberMap (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) :
    AlphaMomentumNumberGraph b α →L[ℂ] PhononNumberFormGraph :=
  (alphaFiberNumberLinear b α (by linarith)).mkContinuous α (alphaFiberNumberLinear_bound b α hα)

def alphaFiberMomentumInput (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : AlphaMomentumNumberGraph b α) (j : Fin 3) : (phononMomentum b j).domain :=
  ⟨alphaFiberAmbient b α u,by
    rw [← alphaFiberInput_val b α u]
    exact (Submodule.mem_iInf _).mp (alphaFiberInput b α u).property (.inl j)⟩

theorem alphaFiberMomentumInput_action (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : AlphaMomentumNumberGraph b α) (j : Fin 3) :
    phononMomentum b j (alphaFiberMomentumInput b α u j) =
      graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u (.inl j) := by
  have h := congrArg (fun v => graphAction (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) v (.inl j))
    ((graphDomainEquiv (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)).apply_symm_apply u)
  change alphaJointMomentumNumber b α (alphaFiberInput b α u) (.inl j) = _ at h
  rw [← h,alphaJointMomentumNumber_apply]
  change phononMomentum b j _ = _
  congr 1
  exact Subtype.ext (alphaFiberInput_val b α u).symm

theorem alphaFiberMomentum_norm_bound (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : AlphaMomentumNumberGraph b α) :
    Real.sqrt (∑ j : Fin 3, ‖phononMomentum b j (alphaFiberMomentumInput b α u j)‖^2) ≤ ‖u‖ := by
  simp_rw [alphaFiberMomentumInput_action]
  have hsq := graphDomain_norm_sq (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type] at hsq
  simp only [Fintype.sum_unique] at hsq
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _, ?_⟩
  have h0 := sq_nonneg ‖alphaFiberAmbient b α u‖
  have h1 := sq_nonneg ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u (.inr ())‖
  change ‖u‖^2 = ‖alphaFiberAmbient b α u‖^2+_ at hsq
  nlinarith

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- The source annihilation pairing as a bounded sesquilinear form on its
exact complete physical graph. The factor alpha^(-1) is not absorbed in N. -/
def weightedFiberAnnihilationForm (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) : BoundedForm (AlphaMomentumNumberGraph b α) :=
  ((α⁻¹ : ℝ) : ℂ) •
    (((ContinuousLinearMap.compL ℂ (AlphaMomentumNumberGraph b α) BosonicFockSpace ℂ).flip
      ((configurationWeightedAnnihilationHalfMap m hm hr hb hp g).comp (alphaFiberNumberMap b α hα))).comp
        ((innerSL ℂ).comp (alphaFiberAmbient b α)))

@[simp] theorem weightedFiberAnnihilationForm_apply (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) (s t : AlphaMomentumNumberGraph b α) :
    weightedFiberAnnihilationForm m hm hr hb hp b α hα g s t =
      ((α⁻¹ : ℝ) : ℂ)*⟪alphaFiberAmbient b α s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp g (alphaFiberNumberMap b α hα t)⟫_ℂ := rfl

theorem weightedFiberAnnihilationForm_sub (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (g h : OneBoson) :
    weightedFiberAnnihilationForm m hm hr hb hp b α hα (g-h) =
      weightedFiberAnnihilationForm m hm hr hb hp b α hα g -
        weightedFiberAnnihilationForm m hm hr hb hp b α hα h := by
  have he := (configurationAnnihilationParameterLinear m hm hb hp hr).map_sub g h
  change configurationWeightedAnnihilationHalfMap m hm hr hb hp (g-h) =
    configurationWeightedAnnihilationHalfMap m hm hr hb hp g -
      configurationWeightedAnnihilationHalfMap m hm hr hb hp h at he
  ext s t
  simp only [weightedFiberAnnihilationForm_apply,he,sub_apply,inner_sub_right]
  ring

/-- Operator-norm ultraviolet error on the exact alpha graph, uniform in
alpha >= 1 and in the upper cutoff. -/
theorem weightedFiberAnnihilationForm_tail_norm (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (α : ℝ) (hα : 1 ≤ α) (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    ‖weightedFiberAnnihilationForm m hm hr hb hp b α hα
        (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)) -
      weightedFiberAnnihilationForm m hm hr hb hp b α hα
        (physicalInverseNormCutoffSmearing c L hL)‖ ≤
      2*r*(Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt L) := by
  let C := Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt L
  have hC : 0 ≤ r*C := mul_nonneg hr (by dsimp [C]; positivity)
  rw [← weightedFiberAnnihilationForm_sub]
  apply (form_norm_le_iff _ (by positivity)).mpr
  intro s t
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
  have hPs : Ps ≤ ‖s‖ := alphaFiberMomentum_norm_bound b α s
  have hPt : Pt ≤ ‖t‖ := alphaFiberMomentum_norm_bound b α t
  have hns : α⁻¹*‖ns‖ ≤ ‖s‖ := alphaFiberNumberLinear_scaled_bound b α hα s
  have hnt : α⁻¹*‖nt‖ ≤ ‖t‖ := alphaFiberNumberLinear_scaled_bound b α hα t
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
  rw [weightedFiberAnnihilationForm_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg hi]
  calc
    _ ≤ α⁻¹*(r*C*(Ps*‖nt‖+‖ns‖*Pt)) := mul_le_mul_of_nonneg_left h hi
    _ = r*C*(Ps*(α⁻¹*‖nt‖)+(α⁻¹*‖ns‖)*Pt) := by ring
    _ ≤ r*C*(‖s‖*‖t‖+‖s‖*‖t‖) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hPs hnt (mul_nonneg hi (norm_nonneg nt)) (norm_nonneg s))
        (mul_le_mul hns hPt (Real.sqrt_nonneg _) (norm_nonneg s))) hC
    _ = _ := by dsimp [C]; ring

/-- The actual finite ultraviolet cutoff on the complete physical graph. -/
def weightedFiberCutoffForm (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (c : ℝ) (ℓ : PositiveCutoff) : BoundedForm (AlphaMomentumNumberGraph b α) :=
  weightedFiberAnnihilationForm m hm hr hb hp b α hα (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)

def weightedFiberCutoffError (r c R : ℝ) : ℝ :=
  2*r*Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt R

variable (b : HilbertBasis J ℂ OneBoson)
  (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
  (α : ℝ) (hα : 1 ≤ α) (c : ℝ)

include hinv

theorem weightedFiberCutoffForm_difference (R : ℝ) (hR : 0 < R)
    (ℓ μ : PositiveCutoff) (hℓ : R ≤ ℓ.val) (hμ : R ≤ μ.val) :
    ‖weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ-
      weightedFiberCutoffForm m hm hr hb hp b α hα c μ‖ ≤ weightedFiberCutoffError r c R := by
  have hc : 0 ≤ 2*r*Real.sqrt (42*unitBallVolume)*|c| := by positivity
  have hord (L M : PositiveCutoff) (h : L.val ≤ M.val) :
      ‖weightedFiberCutoffForm m hm hr hb hp b α hα c M-
        weightedFiberCutoffForm m hm hr hb hp b α hα c L‖ ≤ weightedFiberCutoffError r c L.val := by
    calc
      _ ≤ 2*r*(Real.sqrt (42*unitBallVolume)*|c|/Real.sqrt L.val) :=
        weightedFiberAnnihilationForm_tail_norm m hm hr hb hp b hinv α hα c L.val M.val L.property h
      _ = _ := by unfold weightedFiberCutoffError; ring
  by_cases h : ℓ.val ≤ μ.val
  · calc
      _ = ‖weightedFiberCutoffForm m hm hr hb hp b α hα c μ-
        weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ‖ := norm_sub_rev (weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ)
          (weightedFiberCutoffForm m hm hr hb hp b α hα c μ)
      _ ≤ _ := (hord ℓ μ h).trans (div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hℓ))
  · exact (hord μ ℓ (le_of_not_ge h)).trans
      (div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hμ))

theorem weightedFiberCutoffForm_cauchy :
    CauchySeq (fun n => weightedFiberCutoffForm m hm hr hb hp b α hα c (positiveNatCutoff n)) := by
  have herr : Tendsto (weightedFiberCutoffError r c) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  apply (Metric.cauchySeq_iff (u := fun n => weightedFiberCutoffForm m hm hr hb hp b α hα c (positiveNatCutoff n))).mpr
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 ε hε)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N,hN⟩ := exists_nat_ge R
  refine ⟨N,fun n hn k hk => ?_⟩
  have hℓ : R ≤ (positiveNatCutoff n).val := by
    change R ≤ (n:ℝ)+1
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hμ : R ≤ (positiveNatCutoff k).val := by
    change R ≤ (k:ℝ)+1
    have hh : (N:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [dist_eq_norm (weightedFiberCutoffForm m hm hr hb hp b α hα c (positiveNatCutoff n))
    (weightedFiberCutoffForm m hm hr hb hp b α hα c (positiveNatCutoff k))]
  exact (weightedFiberCutoffForm_difference m hm hr hb hp b hinv α hα c R hR _ _ hℓ hμ).trans_lt
    (hR₀ R (le_max_left _ _))

/-- Norm limit of the actual weighted cutoff annihilation forms. This is
not an annihilation operator with a fictitious uncut L2 form factor. -/
def weightedFiberSingularAnnihilationForm : BoundedForm (AlphaMomentumNumberGraph b α) :=
  (cauchySeq_tendsto_of_complete (weightedFiberCutoffForm_cauchy m hm hr hb hp b hinv α hα c)).choose

theorem weightedFiberSingularAnnihilationForm_nat_tendsto :
    Tendsto (fun n => weightedFiberCutoffForm m hm hr hb hp b α hα c (positiveNatCutoff n)) atTop
      (𝓝 (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c)) :=
  (cauchySeq_tendsto_of_complete (weightedFiberCutoffForm_cauchy m hm hr hb hp b hinv α hα c)).choose_spec

theorem weightedFiberSingularAnnihilationForm_error (R : ℝ) (hR : 0 < R)
    (ℓ : PositiveCutoff) (hℓ : R ≤ ℓ.val) :
    ‖weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ-
      weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c‖ ≤ weightedFiberCutoffError r c R := by
  have hc : Continuous (fun B : BoundedForm (AlphaMomentumNumberGraph b α) =>
    ‖weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ-B‖) := by
    have h := Continuous.dist (α := BoundedForm (AlphaMomentumNumberGraph b α))
      (β := BoundedForm (AlphaMomentumNumberGraph b α))
      (f := fun _ => weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ) (g := id)
      continuous_const continuous_id
    change Continuous (fun B : BoundedForm (AlphaMomentumNumberGraph b α) =>
      dist (weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ) B) at h
    have he : (fun B : BoundedForm (AlphaMomentumNumberGraph b α) =>
        dist (weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ) B) =
        (fun B => ‖weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ-B‖) := by
      funext B
      exact dist_eq_norm (weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ) B
    rw [he] at h
    exact h
  have ht := (hc.tendsto _).comp (weightedFiberSingularAnnihilationForm_nat_tendsto m hm hr hb hp b hinv α hα c)
  apply le_of_tendsto ht
  obtain ⟨N,hN⟩ := exists_nat_ge R
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  apply weightedFiberCutoffForm_difference m hm hr hb hp b hinv α hα c R hR ℓ (positiveNatCutoff n) hℓ
  change R ≤ (n:ℝ)+1
  have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- All positive real cutoffs converge, so the construction is independent
of the chosen cutoff sequence. -/
theorem weightedFiberSingularAnnihilationForm_tendsto :
    Tendsto (weightedFiberCutoffForm m hm hr hb hp b α hα c) atTop
      (𝓝 (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c)) := by
  have herr : Tendsto (weightedFiberCutoffError r c) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  apply (Metric.tendsto_atTop (u := weightedFiberCutoffForm m hm hr hb hp b α hα c)
    (a := weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c)).mpr
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 ε hε)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨⟨R,hR⟩,fun ℓ hℓ => ?_⟩
  rw [dist_eq_norm (weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ)
    (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c)]
  exact (weightedFiberSingularAnnihilationForm_error m hm hr hb hp b hinv α hα c R hR ℓ hℓ).trans_lt
    (hR₀ R (le_max_left _ _))

theorem weightedFiberSingularAnnihilationForm_unique
    (B : BoundedForm (AlphaMomentumNumberGraph b α))
    (hB : Tendsto (weightedFiberCutoffForm m hm hr hb hp b α hα c) atTop (𝓝 B)) :
    B = weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c :=
  tendsto_nhds_unique hB (weightedFiberSingularAnnihilationForm_tendsto m hm hr hb hp b hinv α hα c)

end Spatial.Bosons

end
end
