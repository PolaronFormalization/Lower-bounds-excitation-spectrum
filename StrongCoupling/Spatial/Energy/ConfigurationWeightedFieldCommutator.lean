import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Hessian.Operator.Generators
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations
import StrongCoupling.Spatial.Fourier.MomentumNumberCore

/-!
# Configuration Weighted Field Commutator
-/

section

/-! The weighted momentum commutator is first differentiated after a finite
number cutoff. This never assumes P_f t belongs to E_N for general t. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis
variable {J : Type*}

private def finiteNumberGraphLinear (M : ℕ) : BosonicFockSpace →ₗ[ℂ] PhononNumberFormGraph where
  toFun u := show PhononNumberFormGraph from
    (⟨cutoff Sector M u,scalarDiagonal_cutoff_mem Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ)) M u⟩ :
      (shiftedNumberPower Sector (1/2)).domain)
  map_add' u v := Subtype.ext ((cutoff Sector M).map_add u v)
  map_smul' c u := Subtype.ext ((cutoff Sector M).map_smul c u)

private theorem finiteNumberGraphLinear_bound (M : ℕ) (u : BosonicFockSpace) :
    ‖finiteNumberGraphLinear M u‖ ≤ Real.sqrt (M+1 : ℕ) * ‖u‖ := by
  rw [Spatial.HilbertSpace.weightedDomain_norm]
  change ‖shiftedNumberPower Sector (1/2)
    ⟨cutoff Sector M u,scalarDiagonal_cutoff_mem Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ)) M u⟩‖ ≤ _
  have h : ‖shiftedNumberPower Sector (1/2)
      ⟨cutoff Sector M u,scalarDiagonal_cutoff_mem Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ)) M u⟩‖ ≤
      ‖(Real.sqrt (M+1 : ℕ) : ℂ) • u‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    rw [shiftedNumberPower_apply]
    change ‖((((n : ℝ)+1)^(1/2 : ℝ) : ℝ) : ℂ) • cutoff Sector M u n‖ ≤
      ‖(Real.sqrt (M+1 : ℕ) : ℂ) • u n‖
    rw [cutoff_apply]
    by_cases hn : n ≤ M
    · rw [ite_eq_left hn]
      simp only [norm_smul,Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)+1) (1/2 : ℝ)),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg (u n))
      rw [← Real.sqrt_eq_rpow,Nat.cast_add,Nat.cast_one]
      have hn' : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hn
      exact Real.sqrt_le_sqrt (by linarith)
    · rw [ite_eq_right hn,smul_zero,norm_zero]
      exact norm_nonneg _
  simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h

private def finiteNumberGraphMap (M : ℕ) : BosonicFockSpace →L[ℂ] PhononNumberFormGraph :=
  (finiteNumberGraphLinear M).mkContinuous (Real.sqrt (M+1 : ℕ)) (finiteNumberGraphLinear_bound M)

private theorem finiteNumberGraphMap_embedding (M : ℕ) (u : BosonicFockSpace) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteNumberGraphMap M u) = cutoff Sector M u := by
  rw [numberDomainEmbedding_apply]
  rfl

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

private def finiteWeightedAnnihilationMap (M : ℕ) (g : OneBoson) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  (configurationWeightedAnnihilationHalfMap m hm hr hb hp g).comp (finiteNumberGraphMap M)

private theorem finiteWeightedAnnihilationMap_graph (M : ℕ) (g : OneBoson) (u : BosonicFockSpace) :
    (cutoff Sector M u,finiteWeightedAnnihilationMap m hm hr hb hp M g u) ∈
      (configurationWeightedAnnihilation m hm hb hp g).graph := by
  have h := (configurationWeightedAnnihilation m hm hb hp g).mem_graph
    ⟨(numberHalfWeightedInput (finiteNumberGraphMap M u)).val,
      configurationWeightedAnnihilation_mem m hm hr hb hp g (numberHalfWeightedInput (finiteNumberGraphMap M u))⟩
  change (numberDomainEmbedding (1/2) (by norm_num) (finiteNumberGraphMap M u),
    finiteWeightedAnnihilationMap m hm hr hb hp M g u) ∈ _ at h
  rw [finiteNumberGraphMap_embedding] at h
  exact h

private theorem fockTranslation_cutoff (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (M : ℕ) (u : BosonicFockSpace) :
    fockTranslation b a (cutoff Sector M u) = cutoff Sector M (fockTranslation b a u) := by
  apply lp.ext
  funext n
  rw [fockTranslation_sector,cutoff_apply,cutoff_apply,fockTranslation_sector]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn,ite_eq_left hn]
  · rw [ite_eq_right hn,ite_eq_right hn,map_zero]

private theorem finiteWeightedAnnihilationMap_translation (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (a : Spatial.EuclideanSpace3) (M : ℕ) (g : OneBoson) (u : BosonicFockSpace) :
    fockTranslation b a (finiteWeightedAnnihilationMap m hm hr hb hp M g u) =
      finiteWeightedAnnihilationMap m hm hr hb hp M (oneBosonTranslation a g) (fockTranslation b a u) := by
  have hg := configurationWeightedAnnihilation_translation_graph m hm hb hp b hinv a g _ _
    (finiteWeightedAnnihilationMap_graph m hm hr hb hp M g u)
  rw [fockTranslation_cutoff] at hg
  exact (configurationWeightedAnnihilation m hm hb hp (oneBosonTranslation a g)).mem_graph_snd_inj hg
    (finiteWeightedAnnihilationMap_graph m hm hr hb hp M (oneBosonTranslation a g) (fockTranslation b a u)) rfl

private theorem finiteWeightedAnnihilationMap_sub (M : ℕ) (g h : OneBoson) :
    finiteWeightedAnnihilationMap m hm hr hb hp M (g-h) =
      finiteWeightedAnnihilationMap m hm hr hb hp M g-finiteWeightedAnnihilationMap m hm hr hb hp M h := by
  have hs : configurationWeightedAnnihilationHalfMap m hm hr hb hp (g-h) =
      configurationWeightedAnnihilationHalfMap m hm hr hb hp g-
        configurationWeightedAnnihilationHalfMap m hm hr hb hp h :=
    (configurationAnnihilationParameterLinear m hm hb hp hr).map_sub g h
  unfold finiteWeightedAnnihilationMap
  rw [hs,ContinuousLinearMap.sub_comp]

private theorem finiteWeightedAnnihilationMap_smul (M : ℕ) (c : ℂ) (g : OneBoson) :
    finiteWeightedAnnihilationMap m hm hr hb hp M (c • g) =
      starRingEnd ℂ c • finiteWeightedAnnihilationMap m hm hr hb hp M g := by
  unfold finiteWeightedAnnihilationMap
  rw [configurationWeightedAnnihilationHalfMap_smul,ContinuousLinearMap.smul_comp]

/-- The pairing needed in the commutator, proved on the full original
maximal momentum domain using its actual real Fourier multiplier. -/
theorem phononMomentum_pairing (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u v : (phononMomentum b j).domain) :
    ⟪phononMomentum b j u,v.val⟫_ℂ = ⟪u.val,phononMomentum b j v⟫_ℂ := by
  have hu := (phononMomentum_graph_ae_iff b j _ _).mp ((phononMomentum b j).mem_graph u)
  have hv := (phononMomentum_graph_ae_iff b j _ _).mp ((phononMomentum b j).mem_graph v)
  rw [← (fockPhysicalFourier b).inner_map_map (phononMomentum b j u) v.val,
    ← (fockPhysicalFourier b).inner_map_map u.val (phononMomentum b j v),lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [← (SpatialInteraction.physicalSector n).inner_map_map
      (fockPhysicalFourier b (phononMomentum b j u) n) (fockPhysicalFourier b v.val n),
    ← (SpatialInteraction.physicalSector n).inner_map_map
      (fockPhysicalFourier b u.val n) (fockPhysicalFourier b (phononMomentum b j v) n),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu n,hv n] with K hU hV
  rw [← hU,← hV,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

private theorem smearingTranslation_hasDerivAt (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => oneBosonTranslation (t • momentumAxis j) (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
      (-γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) 0 := by
  simpa only [momentumAxis,StrongCoupling.Analysis.Sobolev.axis,oneBosonTranslation_apply,zero_add,StrongCoupling.Analysis.Sobolev.lpTranslation_zero] using
    StrongCoupling.Pekar.lpTranslation_sobolev_axis_hasDerivAt γ j (0 : Spatial.EuclideanSpace3)

private theorem smearingTranslation_slope_tendsto (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ •
      (oneBosonTranslation (t • momentumAxis j) (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))-
        γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) (𝓝[≠] 0) (𝓝 (-γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j))) := by
  have he (t : ℝ) (v : OneBoson) : t⁻¹ • v = (t : ℂ)⁻¹ • v := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change ((t⁻¹ : ℝ) : ℂ) • v = (t : ℂ)⁻¹ • v
    rw [Complex.ofReal_inv]
  simpa only [zero_add,zero_smul,oneBosonTranslation_apply,StrongCoupling.Analysis.Sobolev.lpTranslation_zero,he] using
    (smearingTranslation_hasDerivAt γ j).tendsto_slope_zero

private theorem finiteWeightedAnnihilationMap_tendsto {l : Filter ℝ} (M : ℕ)
    (g : ℝ → OneBoson) (g₀ : OneBoson) (v : ℝ → BosonicFockSpace) (v₀ : BosonicFockSpace)
    (hg : Tendsto g l (𝓝 g₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun t => finiteWeightedAnnihilationMap m hm hr hb hp M (g t) (v t)) l
      (𝓝 (finiteWeightedAnnihilationMap m hm hr hb hp M g₀ v₀)) := by
  have hV := (finiteNumberGraphMap M).continuous.continuousAt.tendsto.comp hv
  have h := (configurationWeightedAnnihilation_jointContinuous m hm hb hp hr).continuousAt.tendsto.comp
    (hg.prodMk_nhds hV)
  simpa only [Function.comp_def,finiteWeightedAnnihilationMap,ContinuousLinearMap.comp_apply] using h

private theorem finiteWeightedAnnihilationMap_neg (M : ℕ) (g : OneBoson) (u : BosonicFockSpace) :
    finiteWeightedAnnihilationMap m hm hr hb hp M (-g) u =
      -finiteWeightedAnnihilationMap m hm hr hb hp M g u := by
  have h := congrArg (fun T : BosonicFockSpace →L[ℂ] BosonicFockSpace => T u)
    (finiteWeightedAnnihilationMap_smul m hm hr hb hp M (-1) g)
  simpa only [neg_one_smul,map_neg,map_one,neg_smul,one_smul,smul_apply] using h

private theorem finiteWeightedAnnihilationMap_slope (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (M : ℕ) (j : Fin 3) (t : ℝ) (g : OneBoson) (u : BosonicFockSpace) :
    phononTranslationSlope b j t (finiteWeightedAnnihilationMap m hm hr hb hp M g u) =
      finiteWeightedAnnihilationMap m hm hr hb hp M (oneBosonTranslation (t • momentumAxis j) g)
        (phononTranslationSlope b j t u)+
      finiteWeightedAnnihilationMap m hm hr hb hp M
        ((t : ℂ)⁻¹ • (oneBosonTranslation (t • momentumAxis j) g-g)) u := by
  rw [finiteWeightedAnnihilationMap_smul,finiteWeightedAnnihilationMap_sub]
  simp only [map_inv₀,Complex.conj_ofReal,smul_apply,sub_apply]
  change (t : ℂ)⁻¹ • (fockTranslation b (t • momentumAxis j)
      (finiteWeightedAnnihilationMap m hm hr hb hp M g u)-finiteWeightedAnnihilationMap m hm hr hb hp M g u) =
    finiteWeightedAnnihilationMap m hm hr hb hp M (oneBosonTranslation (t • momentumAxis j) g)
      ((t : ℂ)⁻¹ • (fockTranslation b (t • momentumAxis j) u-u))+
    (t : ℂ)⁻¹ • (finiteWeightedAnnihilationMap m hm hr hb hp M (oneBosonTranslation (t • momentumAxis j) g) u-
      finiteWeightedAnnihilationMap m hm hr hb hp M g u)
  rw [finiteWeightedAnnihilationMap_translation m hm hr hb hp b hinv]
  simp only [map_smul,map_sub]
  module

/-- Differentiation is justified only AFTER the finite number cutoff;
all actions here are on the original maximal momentum graph. -/
private theorem finiteWeightedAnnihilationMap_momentum (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (M : ℕ) (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) (u : (phononMomentum b j).domain) :
    ∃ hAu : finiteWeightedAnnihilationMap m hm hr hb hp M (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u.val ∈
        (phononMomentum b j).domain,
      phononMomentum b j ⟨finiteWeightedAnnihilationMap m hm hr hb hp M (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u.val,hAu⟩ =
        finiteWeightedAnnihilationMap m hm hr hb hp M (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (phononMomentum b j u)-
          Complex.I • finiteWeightedAnnihilationMap m hm hr hb hp M (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) u.val := by
  let g := γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  let d := γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)
  have hg : Tendsto (fun t : ℝ => oneBosonTranslation (t • momentumAxis j) g) (𝓝[≠] 0) (𝓝 g) := by
    have h := (smearingTranslation_hasDerivAt γ j).continuousAt.tendsto.mono_left
      (show (𝓝[≠] (0 : ℝ)) ≤ 𝓝 0 from inf_le_left)
    simpa only [zero_smul,oneBosonTranslation_apply,StrongCoupling.Analysis.Sobolev.lpTranslation_zero] using h
  have h₁ := finiteWeightedAnnihilationMap_tendsto m hm hr hb hp M _ _ _ _ hg
    (phononTranslationSlope_tendsto b j u)
  have h₂ := finiteWeightedAnnihilationMap_tendsto m hm hr hb hp M _ _ (fun _ => u.val) u.val
    (smearingTranslation_slope_tendsto γ j) tendsto_const_nhds
  have hlim : Tendsto (fun t : ℝ => phononTranslationSlope b j t
      (finiteWeightedAnnihilationMap m hm hr hb hp M g u.val)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • finiteWeightedAnnihilationMap m hm hr hb hp M g (phononMomentum b j u)-
        finiteWeightedAnnihilationMap m hm hr hb hp M d u.val)) := by
    simpa only [finiteWeightedAnnihilationMap_slope m hm hr hb hp b hinv M j,
      map_smul,finiteWeightedAnnihilationMap_neg,sub_eq_add_neg] using h₁.add h₂
  obtain ⟨hAu,he⟩ := phononTranslationSlope_limit_eq b j _ _ hlim
  refine ⟨hAu,?_⟩
  have hi := congrArg (fun z : BosonicFockSpace => Complex.I • z) he
  simpa only [smul_sub,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] using hi.symm

private theorem configurationWeightedHalf_pairing_graph (g : OneBoson)
    (s : PhononNumberFormGraph) (x y : BosonicFockSpace)
    (hxy : (x,y) ∈ (configurationWeightedAnnihilation m hm hb hp g).graph) :
    ⟪configurationWeightedCreationHalfMap m hm hr hb hp g s,x⟫_ℂ =
      ⟪numberDomainEmbedding (1/2) (by norm_num) s,y⟫_ℂ := by
  obtain ⟨v,hv,hy⟩ := (configurationWeightedAnnihilation m hm hb hp g).mem_graph_iff.mp hxy
  let cs : (configurationWeightedCreation m hm hb hp g).domain :=
    ⟨(show (shiftedNumberPower Sector (1/2)).domain from s).val,
      configurationWeightedCreation_mem m hm hr hb hp g (show (shiftedNumberPower Sector (1/2)).domain from s)⟩
  have h := configurationWeighted_pairing m hm hb hp g cs v
  change ⟪configurationWeightedCreationHalfMap m hm hr hb hp g s,v.val⟫_ℂ =
    ⟪cs.val,configurationWeightedAnnihilation m hm hb hp g v⟫_ℂ at h
  change v.val = x at hv
  have hs : cs.val = numberDomainEmbedding (1/2) (by norm_num) s := by
    rw [numberDomainEmbedding_apply]
    rfl
  rw [hv,hy,hs] at h
  exact h

/-- The test state s need not be truncated: maximal momentum pairing and
the already extended creator pairing apply to every s in the common domain. -/
private theorem finiteWeightedAnnihilationMap_pairing (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (M : ℕ) (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) (s : PhononNumberFormGraph)
    (hs : numberDomainEmbedding (1/2) (by norm_num) s ∈ (phononMomentum b j).domain)
    (t : (phononMomentum b j).domain) :
    ⟪phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs⟩,
      finiteWeightedAnnihilationMap m hm hr hb hp M (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) t.val⟫_ℂ-
    ⟪configurationWeightedCreationHalfMap m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) s,
      cutoff Sector M (phononMomentum b j t)⟫_ℂ =
    -Complex.I * ⟪numberDomainEmbedding (1/2) (by norm_num) s,
      finiteWeightedAnnihilationMap m hm hr hb hp M (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) t.val⟫_ℂ := by
  obtain ⟨hAt,hact⟩ := finiteWeightedAnnihilationMap_momentum m hm hr hb hp b hinv M γ j t
  have hP := phononMomentum_pairing b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs⟩ ⟨_,hAt⟩
  have hC := configurationWeightedHalf_pairing_graph m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) s _ _
    (finiteWeightedAnnihilationMap_graph m hm hr hb hp M (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (phononMomentum b j t))
  rw [hact,inner_sub_right,inner_smul_right,← hC] at hP
  rw [hP]
  ring

private theorem finiteNumberGraphMap_cutoff (M : ℕ) (u : PhononNumberFormGraph) :
    finiteNumberGraphMap M (numberDomainEmbedding (1/2) (by norm_num) u) =
      numberWeightedCutoff Sector (1/2) (by norm_num) M u := by
  apply Subtype.ext
  exact congrArg (cutoff Sector M) (numberDomainEmbedding_apply (1/2) (by norm_num) u)

private theorem finiteWeightedAnnihilationMap_cutoff_tendsto (g : OneBoson) (u : PhononNumberFormGraph) :
    Tendsto (fun M => finiteWeightedAnnihilationMap m hm hr hb hp M g
      (numberDomainEmbedding (1/2) (by norm_num) u)) atTop
      (𝓝 (configurationWeightedAnnihilationHalfMap m hm hr hb hp g u)) := by
  have h := (configurationWeightedAnnihilationHalfMap m hm hr hb hp g).continuous.continuousAt.tendsto.comp
    (numberWeightedCutoff_tendsto Sector (1/2) (by norm_num) u)
  simpa only [Function.comp_def,finiteWeightedAnnihilationMap,ContinuousLinearMap.comp_apply,
    finiteNumberGraphMap_cutoff] using h

private theorem configurationWeightedAnnihilation_component_commutator (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) (s t : PhononNumberFormGraph)
    (hs : numberDomainEmbedding (1/2) (by norm_num) s ∈ (phononMomentum b j).domain)
    (ht : numberDomainEmbedding (1/2) (by norm_num) t ∈ (phononMomentum b j).domain) :
    ⟪phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs⟩,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) t⟫_ℂ-
    ⟪configurationWeightedCreationHalfMap m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) s,
      phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) t,ht⟩⟫_ℂ =
    -Complex.I * ⟪numberDomainEmbedding (1/2) (by norm_num) s,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) t⟫_ℂ := by
  let u : (phononMomentum b j).domain := ⟨numberDomainEmbedding (1/2) (by norm_num) t,ht⟩
  have hA := finiteWeightedAnnihilationMap_cutoff_tendsto m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) t
  have hD := finiteWeightedAnnihilationMap_cutoff_tendsto m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) t
  have hP := cutoff_tendsto Sector (phononMomentum b j u)
  have hL := ((tendsto_const_nhds
      (x := phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs⟩)).inner (𝕜 := ℂ) hA).sub
    ((tendsto_const_nhds
      (x := configurationWeightedCreationHalfMap m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) s)).inner (𝕜 := ℂ) hP)
  have hR := (tendsto_const_nhds (x := -Complex.I)).mul
    ((tendsto_const_nhds (x := numberDomainEmbedding (1/2) (by norm_num) s)).inner (𝕜 := ℂ) hD)
  have hE := (Eventually.of_forall (fun M : ℕ =>
    (finiteWeightedAnnihilationMap_pairing m hm hr hb hp b hinv M γ j s hs u).symm) : ∀ᶠ M : ℕ in atTop, _)
  exact tendsto_nhds_unique hL (hR.congr' hE)

/-- The weighted commutator pairing on D(P_f) intersect E_N.
The scalar derivative is the actual weak H1 coordinate, and no derivative
of R or extra P_f t in E_N hypothesis is introduced. -/
theorem configurationWeightedAnnihilation_commutator (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s t : PhononNumberFormGraph)
    (hs : ∀ j, numberDomainEmbedding (1/2) (by norm_num) s ∈ (phononMomentum b j).domain)
    (ht : ∀ j, numberDomainEmbedding (1/2) (by norm_num) t ∈ (phononMomentum b j).domain) (j : Fin 3) :
    ⟪phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) s,hs j⟩,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) t⟫_ℂ-
    ⟪configurationWeightedCreationHalfMap m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) s,
      phononMomentum b j ⟨numberDomainEmbedding (1/2) (by norm_num) t,ht j⟩⟫_ℂ =
    -Complex.I * ⟪numberDomainEmbedding (1/2) (by norm_num) s,
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (γ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) t⟫_ℂ :=
  configurationWeightedAnnihilation_component_commutator m hm hr hb hp b hinv γ j s t (hs j) (ht j)

end Spatial.Bosons

end
end
