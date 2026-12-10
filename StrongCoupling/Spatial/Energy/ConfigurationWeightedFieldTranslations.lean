import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomains

/-!
# Configuration Weighted Field Translations
-/

section

/-! Dependence on the smearing parameter for the actual weighted fields.
These identities provide the continuous parameter interface needed for
strongly measurable electron-dependent L² smearings. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem configurationWeightedContraction_add (g h : OneBoson) (n : ℕ) :
    configurationWeightedContraction m hm hb (g+h) n =
      configurationWeightedContraction m hm hb g n + configurationWeightedContraction m hm hb h n := by
  have hs : ordinaryKernel (g+h) = ordinaryKernel g + ordinaryKernel h :=
    (ContinuousLinearMap.toSpanSingletonLIE ℂ OneBoson).map_add g h
  unfold configurationWeightedContraction kernelAnnihilationRaw
  rw [hs,map_add]
  simp only [amplify,ContinuousLinearMap.add_compLpL,ContinuousLinearMap.add_comp]

theorem configurationWeightedContraction_smul (c : ℂ) (g : OneBoson) (n : ℕ) :
    configurationWeightedContraction m hm hb (c • g) n =
      starRingEnd ℂ c • configurationWeightedContraction m hm hb g n := by
  have hs : ordinaryKernel (c • g) = c • ordinaryKernel g :=
    (ContinuousLinearMap.toSpanSingletonLIE ℂ OneBoson).map_smul c g
  unfold configurationWeightedContraction kernelAnnihilationRaw
  rw [hs,map_smulₛₗ]
  simp only [amplify,ContinuousLinearMap.smul_compLpL,ContinuousLinearMap.smul_comp]

theorem configurationWeightedSectorAnnihilation_add (g h : OneBoson) (n : ℕ) :
    configurationWeightedSectorAnnihilation m hm hb hp (g+h) n =
      configurationWeightedSectorAnnihilation m hm hb hp g n +
        configurationWeightedSectorAnnihilation m hm hb hp h n := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [add_apply]
  apply (SpatialInteraction.physicalSector n).injective
  rw [map_add,configurationWeightedSectorAnnihilation_kernel,
    configurationWeightedSectorAnnihilation_kernel,configurationWeightedSectorAnnihilation_kernel,
    configurationWeightedContraction_add]
  simp only [add_apply,smul_add]

theorem configurationWeightedSectorAnnihilation_smul (c : ℂ) (g : OneBoson) (n : ℕ) :
    configurationWeightedSectorAnnihilation m hm hb hp (c • g) n =
      starRingEnd ℂ c • configurationWeightedSectorAnnihilation m hm hb hp g n := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [smul_apply]
  apply (SpatialInteraction.physicalSector n).injective
  rw [map_smul,configurationWeightedSectorAnnihilation_kernel,
    configurationWeightedSectorAnnihilation_kernel,configurationWeightedContraction_smul]
  simp only [smul_apply]
  exact smul_comm _ _ _

theorem configurationWeightedSectorCreation_add (g h : OneBoson) (n : ℕ) :
    configurationWeightedSectorCreation m hm hb hp (g+h) n =
      configurationWeightedSectorCreation m hm hb hp g n +
        configurationWeightedSectorCreation m hm hb hp h n := by
  unfold configurationWeightedSectorCreation
  rw [configurationWeightedSectorAnnihilation_add,map_add]

theorem configurationWeightedSectorCreation_smul (c : ℂ) (g : OneBoson) (n : ℕ) :
    configurationWeightedSectorCreation m hm hb hp (c • g) n =
      c • configurationWeightedSectorCreation m hm hb hp g n := by
  unfold configurationWeightedSectorCreation
  rw [configurationWeightedSectorAnnihilation_smul,map_smulₛₗ]
  simp

variable (hr : 0 ≤ r)

theorem configurationWeightedAnnihilationHalfMap_sector (g : OneBoson) (u : PhononNumberFormGraph) (n : ℕ) :
    configurationWeightedAnnihilationHalfMap m hm hr hb hp g u n =
      configurationWeightedSectorAnnihilation m hm hb hp g n ((numberHalfWeightedInput u).val (n+1)) :=
  maximalSectorAnnihilation_apply _ _ n

theorem configurationWeightedCreationHalfMap_zero (g : OneBoson) (u : PhononNumberFormGraph) :
    configurationWeightedCreationHalfMap m hm hr hb hp g u 0 = 0 := maximalSectorCreation_zero _ _

theorem configurationWeightedCreationHalfMap_succ (g : OneBoson) (u : PhononNumberFormGraph) (n : ℕ) :
    configurationWeightedCreationHalfMap m hm hr hb hp g u (n+1) =
      configurationWeightedSectorCreation m hm hb hp g n
        ((show (shiftedNumberPower Sector (1/2)).domain from u).val n) :=
  maximalSectorCreation_succ _ _ n

theorem configurationWeightedAnnihilationHalfMap_add (g h : OneBoson) :
    configurationWeightedAnnihilationHalfMap m hm hr hb hp (g+h) =
      configurationWeightedAnnihilationHalfMap m hm hr hb hp g+
        configurationWeightedAnnihilationHalfMap m hm hr hb hp h := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  simp only [add_apply,lp.coeFn_add,Pi.add_apply,
    configurationWeightedAnnihilationHalfMap_sector,configurationWeightedSectorAnnihilation_add]

theorem configurationWeightedAnnihilationHalfMap_smul (c : ℂ) (g : OneBoson) :
    configurationWeightedAnnihilationHalfMap m hm hr hb hp (c • g) =
      starRingEnd ℂ c • configurationWeightedAnnihilationHalfMap m hm hr hb hp g := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  simp only [smul_apply,lp.coeFn_smul,Pi.smul_apply,
    configurationWeightedAnnihilationHalfMap_sector,configurationWeightedSectorAnnihilation_smul]

theorem configurationWeightedCreationHalfMap_add (g h : OneBoson) :
    configurationWeightedCreationHalfMap m hm hr hb hp (g+h) =
      configurationWeightedCreationHalfMap m hm hr hb hp g+
        configurationWeightedCreationHalfMap m hm hr hb hp h := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [add_apply,lp.coeFn_add,Pi.add_apply,
      configurationWeightedCreationHalfMap_zero,add_zero]
  | succ n =>
    simp only [add_apply,lp.coeFn_add,Pi.add_apply,
      configurationWeightedCreationHalfMap_succ,configurationWeightedSectorCreation_add]

theorem configurationWeightedCreationHalfMap_smul (c : ℂ) (g : OneBoson) :
    configurationWeightedCreationHalfMap m hm hr hb hp (c • g) =
      c • configurationWeightedCreationHalfMap m hm hr hb hp g := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [smul_apply,lp.coeFn_smul,Pi.smul_apply,
      configurationWeightedCreationHalfMap_zero,smul_zero]
  | succ n =>
    simp only [smul_apply,lp.coeFn_smul,Pi.smul_apply,
      configurationWeightedCreationHalfMap_succ,configurationWeightedSectorCreation_smul]

def configurationAnnihilationParameterLinear : OneBoson →ₗ⋆[ℂ] (PhononNumberFormGraph →L[ℂ] BosonicFockSpace) where
  toFun := configurationWeightedAnnihilationHalfMap m hm hr hb hp
  map_add' := configurationWeightedAnnihilationHalfMap_add m hm hb hp hr
  map_smul' := configurationWeightedAnnihilationHalfMap_smul m hm hb hp hr

def configurationCreationParameterLinear : OneBoson →ₗ[ℂ] (PhononNumberFormGraph →L[ℂ] BosonicFockSpace) where
  toFun := configurationWeightedCreationHalfMap m hm hr hb hp
  map_add' := configurationWeightedCreationHalfMap_add m hm hb hp hr
  map_smul' := configurationWeightedCreationHalfMap_smul m hm hb hp hr

def configurationWeightedAnnihilationParameterMap : OneBoson →L⋆[ℂ] (PhononNumberFormGraph →L[ℂ] BosonicFockSpace) := by
  let L : OneBoson →ₗ⋆[ℂ] (PhononNumberFormGraph →L[ℂ] BosonicFockSpace) :=
    configurationAnnihilationParameterLinear m hm hb hp hr
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := OneBoson)
    (F := PhononNumberFormGraph →L[ℂ] BosonicFockSpace) L r ?_
  intro g
  change ‖configurationWeightedAnnihilationHalfMap m hm hr hb hp g‖ ≤ r*‖g‖
  exact (configurationWeightedAnnihilationHalfMap_norm m hm hr hb hp g).trans_eq (mul_comm _ _)

def configurationWeightedCreationParameterMap : OneBoson →L[ℂ] (PhononNumberFormGraph →L[ℂ] BosonicFockSpace) := by
  let L : OneBoson →ₗ[ℂ] (PhononNumberFormGraph →L[ℂ] BosonicFockSpace) :=
    configurationCreationParameterLinear m hm hb hp hr
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := OneBoson)
    (F := PhononNumberFormGraph →L[ℂ] BosonicFockSpace) L r ?_
  intro g
  change ‖configurationWeightedCreationHalfMap m hm hr hb hp g‖ ≤ r*‖g‖
  exact (configurationWeightedCreationHalfMap_norm m hm hr hb hp g).trans_eq (mul_comm _ _)

theorem configurationWeightedAnnihilation_jointContinuous :
    Continuous (fun p : OneBoson × PhononNumberFormGraph => configurationWeightedAnnihilationHalfMap m hm hr hb hp p.1 p.2) := by
  change Continuous (fun p : OneBoson × PhononNumberFormGraph => (configurationWeightedAnnihilationParameterMap m hm hb hp hr p.1) p.2)
  exact ((configurationWeightedAnnihilationParameterMap m hm hb hp hr).continuous.comp continuous_fst).clm_apply continuous_snd

theorem configurationWeightedCreation_jointContinuous :
    Continuous (fun p : OneBoson × PhononNumberFormGraph => configurationWeightedCreationHalfMap m hm hr hb hp p.1 p.2) := by
  change Continuous (fun p : OneBoson × PhononNumberFormGraph => (configurationWeightedCreationParameterMap m hm hb hp hr p.1) p.2)
  exact ((configurationWeightedCreationParameterMap m hm hb hp hr).continuous.comp continuous_fst).clm_apply continuous_snd

end Spatial.Bosons

end
end

section

/-! Translation covariance of the actual rough configuration-weighted
fields. Product-tensor density and the existing raw insertion pairing avoid
reproving scalar slicing or differentiating the measurable coefficient. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}

theorem configurationUnitary_creationRaw (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (g : OneBoson) (n : ℕ) (u : AmbientSector n) :
    configurationUnitary b U (n+1) (kernelCreationRaw (ordinaryKernel g) n u) =
      kernelCreationRaw (ordinaryKernel (U g)) n (configurationUnitary b U n u) := by
  have he : (configurationUnitary b U (n+1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (kernelCreationRaw (ordinaryKernel g) n) =
      (kernelCreationRaw (ordinaryKernel (U g)) n).comp
        (configurationUnitary b U n).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (rawTensor_span_dense n)
    rintro v ⟨f,rfl⟩
    change configurationUnitary b U (n+1) (kernelCreationRaw (ordinaryKernel g) n (rawTensor n f)) =
      kernelCreationRaw (ordinaryKernel (U g)) n (configurationUnitary b U n (rawTensor n f))
    simp only [ordinaryKernelCreationRaw,
      creationPrepend_tensor,configurationUnitary_rawTensor]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact congrArg (fun T : AmbientSector n →L[ℂ] AmbientSector (n+1) => T u) he

theorem configurationUnitary_annihilationRaw (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (g : OneBoson) (n : ℕ) (v : AmbientSector (n+1)) :
    configurationUnitary b U n (kernelAnnihilationRaw (ordinaryKernel g) n v) =
      kernelAnnihilationRaw (ordinaryKernel (U g)) n (configurationUnitary b U (n+1) v) := by
  apply ext_inner_left ℂ
  intro u
  have hi := (configurationUnitary b U n).inner_map_map ((configurationUnitary b U n).symm u)
    (kernelAnnihilationRaw (ordinaryKernel g) n v)
  rw [LinearIsometryEquiv.apply_symm_apply] at hi
  calc
    _ = ⟪(configurationUnitary b U n).symm u,kernelAnnihilationRaw (ordinaryKernel g) n v⟫_ℂ := hi
    _ = ⟪kernelCreationRaw (ordinaryKernel g) n ((configurationUnitary b U n).symm u),v⟫_ℂ :=
      (kernelRaw_pairing _ _ _ _).symm
    _ = ⟪configurationUnitary b U (n+1)
          (kernelCreationRaw (ordinaryKernel g) n ((configurationUnitary b U n).symm u)),
        configurationUnitary b U (n+1) v⟫_ℂ := ((configurationUnitary b U (n+1)).inner_map_map _ _).symm
    _ = ⟪kernelCreationRaw (ordinaryKernel (U g)) n u,configurationUnitary b U (n+1) v⟫_ℂ := by
      rw [configurationUnitary_creationRaw,LinearIsometryEquiv.apply_symm_apply]
    _ = _ := kernelRaw_pairing _ _ _ _

theorem configurationUnitary_translation (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (n : ℕ) (u : AmbientSector n) :
    configurationUnitary b (oneBosonTranslation a) n u = configurationTranslation n a u := by
  have he : (configurationUnitary b (oneBosonTranslation a) n).toContinuousLinearEquiv.toContinuousLinearMap =
      (configurationTranslation n a).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (rawTensor_span_dense n)
    rintro v ⟨f,rfl⟩
    exact (configurationUnitary_rawTensor b (oneBosonTranslation a) n f).trans
      (configurationTranslation_rawTensor n a f).symm
  exact congrArg (fun T : AmbientSector n →L[ℂ] AmbientSector n => T u) he

theorem configurationTranslation_annihilationRaw (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (g : OneBoson) (n : ℕ) (u : AmbientSector (n+1)) :
    configurationTranslation n a (kernelAnnihilationRaw (ordinaryKernel g) n u) =
      kernelAnnihilationRaw (ordinaryKernel (oneBosonTranslation a g)) n (configurationTranslation (n+1) a u) := by
  simpa only [configurationUnitary_translation] using
    configurationUnitary_annihilationRaw b (oneBosonTranslation a) g n u

private theorem boundedConfigurationMultiplier_translation (n : ℕ)
    (m : Coordinates n → ℂ) (hm : Measurable m) {r : ℝ}
    (hb : ∀ᵐ K ∂sectorMeasure n, ‖m K‖ ≤ r) (a : Spatial.EuclideanSpace3)
    (hinv : ∀ K, m (configurationShift n a K) = m K) (u : AmbientSector n) :
    configurationTranslation n a (Spatial.Analysis.boundedMultiplier m hm hb u) =
      Spatial.Analysis.boundedMultiplier m hm hb (configurationTranslation n a u) := by
  apply Lp.ext
  have hs := (configurationShift_preserving n a).quasiMeasurePreserving.ae
    (Spatial.Analysis.boundedMultiplier_ae m hm hb u)
  filter_upwards [configurationTranslation_ae n a (Spatial.Analysis.boundedMultiplier m hm hb u),
    Spatial.Analysis.boundedMultiplier_ae m hm hb (configurationTranslation n a u),
    configurationTranslation_ae n a u,hs] with K ht hM hu hs
  calc
    _ = _ := ht
    _ = m (configurationShift n a K) • u (configurationShift n a K) := hs.symm
    _ = m K • configurationTranslation n a u K := by rw [hinv,← hu]
    _ = _ := hM

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)

theorem configurationWeightedContraction_translation (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (a : Spatial.EuclideanSpace3) (g : OneBoson) (n : ℕ) (u : AmbientSector (n+1)) :
    configurationTranslation n a (configurationWeightedContraction m hm hb g n u) =
      configurationWeightedContraction m hm hb (oneBosonTranslation a g) n (configurationTranslation (n+1) a u) := by
  change configurationTranslation n a (kernelAnnihilationRaw (ordinaryKernel g) n
      (Spatial.Analysis.boundedMultiplier (m n) (hm n) (hb n) u)) = _
  rw [configurationTranslation_annihilationRaw b,
    boundedConfigurationMultiplier_translation (n+1) (m n) (hm n) (hb n) a (hinv n a)]
  rfl

/-- The source simultaneous-translation invariance becomes precisely the
coefficient invariance used in the raw contraction. -/
theorem configurationWeightProfile_translation
    (R : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (hRt : ∀ n (a : Spatial.EuclideanSpace3) Y y,
      R n ((fun i => Y i+a),y+a) = R n (Y,y))
    (n : ℕ) (a : Spatial.EuclideanSpace3) (K : Coordinates (n+1)) :
    configurationWeightProfile R n (configurationShift (n+1) a K) = configurationWeightProfile R n K := by
  simpa only [configurationWeightProfile,splitCoordinates_apply,Prod.swap_prod_mk,
    Fin.zero_succAbove,configurationShift,sub_eq_add_neg] using hRt n (-a) (fun i => K i.succ) (K 0)

private theorem physicalSector_sectorTranslation (n : ℕ) (a : Spatial.EuclideanSpace3) (u : Sector n) :
    SpatialInteraction.physicalSector n (sectorTranslation n a u) =
      configurationTranslation n a (SpatialInteraction.physicalSector n u) := by
  simpa only [ordinarySectorKernel_physicalSector] using sectorTranslation_kernel n a u

variable (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem configurationWeightedSectorAnnihilation_translation (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (a : Spatial.EuclideanSpace3) (g : OneBoson) (n : ℕ) (u : Sector (n+1)) :
    sectorTranslation n a (configurationWeightedSectorAnnihilation m hm hb hp g n u) =
      configurationWeightedSectorAnnihilation m hm hb hp (oneBosonTranslation a g) n (sectorTranslation (n+1) a u) := by
  apply (SpatialInteraction.physicalSector n).injective
  simp only [physicalSector_sectorTranslation,configurationWeightedSectorAnnihilation_kernel,map_smul]
  exact congrArg (fun z : AmbientSector n => (Real.sqrt (n+1 : ℕ) : ℂ) • z)
    (configurationWeightedContraction_translation m hm hb b hinv a g n (SpatialInteraction.physicalSector (n+1) u))

/-- Exact covariance on the full original maximal annihilation graph.
In particular it holds on the original number form domain. -/
theorem configurationWeightedAnnihilation_translation_graph (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (a : Spatial.EuclideanSpace3) (g : OneBoson) (v w : BosonicFockSpace)
    (h : (v,w) ∈ (configurationWeightedAnnihilation m hm hb hp g).graph) :
    (fockTranslation b a v,fockTranslation b a w) ∈
      (configurationWeightedAnnihilation m hm hb hp (oneBosonTranslation a g)).graph := by
  change (v,w) ∈ (sectorOutputMap (annihilationSectorOutput
    (configurationWeightedSectorAnnihilation m hm hb hp g))).graph at h
  change (fockTranslation b a v,fockTranslation b a w) ∈
    (sectorOutputMap (annihilationSectorOutput
      (configurationWeightedSectorAnnihilation m hm hb hp (oneBosonTranslation a g)))).graph
  rw [sectorOutputMap_graph] at h ⊢
  intro n
  change fockTranslation b a w n =
    configurationWeightedSectorAnnihilation m hm hb hp (oneBosonTranslation a g) n (fockTranslation b a v (n+1))
  have hn : w n = configurationWeightedSectorAnnihilation m hm hb hp g n (v (n+1)) := h n
  rw [fockTranslation_sector,fockTranslation_sector,hn]
  exact configurationWeightedSectorAnnihilation_translation m hm hb hp b hinv a g n (v (n+1))

end Spatial.Bosons

end
end
