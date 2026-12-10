import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldCommutator
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations
import StrongCoupling.Spatial.Fock.BochnerGraph

/-!
# Configuration Weighted Field Domains Closure
-/

section

/-! Measurable electron-dependent configuration-weighted fields, using the
existing original number graph and its Bochner identification. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

private theorem numberGraphFieldFamily_memLp
    (T : Spatial.EuclideanSpace3 → PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (hT : AEStronglyMeasurable T volume) {B : ℝ} (hb : ∀ᵐ x ∂volume, ‖T x‖ ≤ B)
    (u : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    MemLp (fun x => T x (u x)) 2 volume := by
  have hc : Continuous (fun p : (PhononNumberFormGraph →L[ℂ] BosonicFockSpace) × PhononNumberFormGraph => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply (Lp.memLp u).of_le_mul (hc.comp_aestronglyMeasurable (hT.prodMk (Lp.aestronglyMeasurable u)))
  filter_upwards [hb] with x hx
  exact ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg (u x)))

private def numberGraphFieldFamilyValue
    (T : Spatial.EuclideanSpace3 → PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (hT : AEStronglyMeasurable T volume) {B : ℝ} (hb : ∀ᵐ x ∂volume, ‖T x‖ ≤ B)
    (u : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) : ElectronPhononSpace :=
  (numberGraphFieldFamily_memLp T hT hb u).toLp (fun x => T x (u x))

private theorem numberGraphFieldFamilyValue_ae
    (T : Spatial.EuclideanSpace3 → PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (hT : AEStronglyMeasurable T volume) {B : ℝ} (hb : ∀ᵐ x ∂volume, ‖T x‖ ≤ B)
    (u : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    numberGraphFieldFamilyValue T hT hb u =ᵐ[volume] (fun x => T x (u x)) :=
  (numberGraphFieldFamily_memLp T hT hb u).coeFn_toLp

private def numberGraphFieldFamilyLinear
    (T : Spatial.EuclideanSpace3 → PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (hT : AEStronglyMeasurable T volume) {B : ℝ} (hb : ∀ᵐ x ∂volume, ‖T x‖ ≤ B) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) →ₗ[ℂ] ElectronPhononSpace where
  toFun := numberGraphFieldFamilyValue T hT hb
  map_add' u v := by
    apply Lp.ext
    filter_upwards [numberGraphFieldFamilyValue_ae T hT hb (u+v),
      numberGraphFieldFamilyValue_ae T hT hb u,numberGraphFieldFamilyValue_ae T hT hb v,
      Lp.coeFn_add u v,Lp.coeFn_add (numberGraphFieldFamilyValue T hT hb u) (numberGraphFieldFamilyValue T hT hb v)]
      with x huv hu hv hs ht
    simp only [Pi.add_apply] at hs ht
    rw [huv,ht,hu,hv,hs,map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [numberGraphFieldFamilyValue_ae T hT hb (c • u),
      numberGraphFieldFamilyValue_ae T hT hb u,Lp.coeFn_smul c u,
      Lp.coeFn_smul c (numberGraphFieldFamilyValue T hT hb u)] with x hcu hu hs ht
    simp only [Pi.smul_apply] at hs ht
    simp only [RingHom.id_apply]
    rw [hcu,ht,hu,hs,map_smul]

private theorem numberGraphFieldFamilyValue_bound
    (T : Spatial.EuclideanSpace3 → PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (hT : AEStronglyMeasurable T volume) {B : ℝ} (hb : ∀ᵐ x ∂volume, ‖T x‖ ≤ B)
    (u : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖numberGraphFieldFamilyValue T hT hb u‖ ≤ B * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [numberGraphFieldFamilyValue_ae T hT hb u,hb] with x hx hB
  rw [hx]
  exact ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg (u x)))

private def numberGraphFieldFamilyMap
    (T : Spatial.EuclideanSpace3 → PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (hT : AEStronglyMeasurable T volume) {B : ℝ} (hb : ∀ᵐ x ∂volume, ‖T x‖ ≤ B) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] ElectronPhononSpace :=
  (numberGraphFieldFamilyLinear T hT hb).mkContinuous B (numberGraphFieldFamilyValue_bound T hT hb)

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem configurationWeightedAnnihilationFamily_measurable (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x)) volume := by
  change AEStronglyMeasurable (fun x => configurationWeightedAnnihilationParameterMap m hm hb hp hr (g x)) volume
  exact (configurationWeightedAnnihilationParameterMap m hm hb hp hr).continuous.comp_aestronglyMeasurable hg

theorem configurationWeightedCreationFamily_measurable (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun x => configurationWeightedCreationHalfMap m hm hr hb hp (g x)) volume := by
  change AEStronglyMeasurable (fun x => configurationWeightedCreationParameterMap m hm hb hp hr (g x)) volume
  exact (configurationWeightedCreationParameterMap m hm hb hp hr).continuous.comp_aestronglyMeasurable hg

theorem configurationWeightedAnnihilationFamily_bound (g : Spatial.EuclideanSpace3 → OneBoson)
    {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) :
    ∀ᵐ x ∂volume, ‖configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x)‖ ≤ C*r := by
  filter_upwards [hG] with x hx
  exact (configurationWeightedAnnihilationHalfMap_norm m hm hr hb hp (g x)).trans
    (mul_le_mul_of_nonneg_right hx hr)

theorem configurationWeightedCreationFamily_bound (g : Spatial.EuclideanSpace3 → OneBoson)
    {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) :
    ∀ᵐ x ∂volume, ‖configurationWeightedCreationHalfMap m hm hr hb hp (g x)‖ ≤ C*r := by
  filter_upwards [hG] with x hx
  exact (configurationWeightedCreationHalfMap_norm m hm hr hb hp (g x)).trans
    (mul_le_mul_of_nonneg_right hx hr)

/-- Actual full-space weighted annihilation on the original complete
physical number graph, for an AE strongly measurable uniformly bounded g_x. -/
def configurationWeightedFullAnnihilation (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) :
    PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) →L[ℂ] ElectronPhononSpace :=
  (numberGraphFieldFamilyMap (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x))
    (configurationWeightedAnnihilationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedAnnihilationFamily_bound m hm hr hb hp g hG)).comp
    (numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm.toContinuousLinearEquiv.toContinuousLinearMap

def configurationWeightedFullCreation (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) :
    PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) →L[ℂ] ElectronPhononSpace :=
  (numberGraphFieldFamilyMap (fun x => configurationWeightedCreationHalfMap m hm hr hb hp (g x))
    (configurationWeightedCreationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedCreationFamily_bound m hm hr hb hp g hG)).comp
    (numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem configurationWeightedFullAnnihilation_ae (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C)
    (u : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    configurationWeightedFullAnnihilation m hm hr hb hp g hg hG u =ᵐ[volume]
      (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x)
        ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u x)) :=
  numberGraphFieldFamilyValue_ae
    (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x))
    (configurationWeightedAnnihilationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedAnnihilationFamily_bound m hm hr hb hp g hG)
    ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u)

theorem configurationWeightedFullCreation_ae (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C)
    (u : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    configurationWeightedFullCreation m hm hr hb hp g hg hG u =ᵐ[volume]
      (fun x => configurationWeightedCreationHalfMap m hm hr hb hp (g x)
        ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u x)) :=
  numberGraphFieldFamilyValue_ae
    (fun x => configurationWeightedCreationHalfMap m hm hr hb hp (g x))
    (configurationWeightedCreationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedCreationFamily_bound m hm hr hb hp g hG)
    ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u)

theorem configurationWeightedFullAnnihilation_norm (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (hC : 0 ≤ C) :
    ‖configurationWeightedFullAnnihilation m hm hr hb hp g hg hG‖ ≤ C*r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hr)
  intro u
  have h := numberGraphFieldFamilyValue_bound
    (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x))
    (configurationWeightedAnnihilationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedAnnihilationFamily_bound m hm hr hb hp g hG)
    ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u)
  change ‖numberGraphFieldFamilyValue
    (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (g x))
    (configurationWeightedAnnihilationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedAnnihilationFamily_bound m hm hr hb hp g hG)
    ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u)‖ ≤ _
  simpa only [LinearIsometryEquiv.norm_map] using h

theorem configurationWeightedFullCreation_norm (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (hC : 0 ≤ C) :
    ‖configurationWeightedFullCreation m hm hr hb hp g hg hG‖ ≤ C*r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hr)
  intro u
  have h := numberGraphFieldFamilyValue_bound
    (fun x => configurationWeightedCreationHalfMap m hm hr hb hp (g x))
    (configurationWeightedCreationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedCreationFamily_bound m hm hr hb hp g hG)
    ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u)
  change ‖numberGraphFieldFamilyValue
    (fun x => configurationWeightedCreationHalfMap m hm hr hb hp (g x))
    (configurationWeightedCreationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedCreationFamily_bound m hm hr hb hp g hG)
    ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u)‖ ≤ _
  simpa only [LinearIsometryEquiv.norm_map] using h

/-- The Bochner number-graph identification retains the actual original
number-half action, not just an equivalent graph norm. -/
theorem numberGraphInclude_numberHalf_graph
    (G : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (numberGraphIncludeL2 (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) G,
      numberHalfMap.compLp G) ∈ (physicalNumberPower (1/2)).graph := by
  have hc : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n,
      numberHalfMap.compLp G x n = (numberPowerCoefficient (1/2) n : ℂ) •
        numberGraphIncludeL2 (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) G x n := by
    filter_upwards [(numberDomainInclusion Sector (1/2) (by norm_num)).coeFn_compLp G,
      numberHalfMap.coeFn_compLp G] with x hi hn
    change numberGraphIncludeL2 (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) G x =
      numberDomainInclusion Sector (1/2) (by norm_num) (G x) at hi
    intro n
    rw [hi,hn]
    change (numberPowerCoefficient (1/2) n : ℂ) • numberDomainEmbedding (1/2) (by norm_num) (G x) n = _
    rw [numberDomainEmbedding_apply,numberDomainInclusion_apply]
    rfl
  have hmem := (bochnerDiagonal_domain_iff_coordinates (volume : Measure Spatial.EuclideanSpace3) Sector
    (numberPowerCoefficient (1/2)) _).mpr ⟨numberHalfMap.compLp G,hc⟩
  let v : (physicalNumberPower (1/2)).domain := ⟨_,hmem⟩
  apply (physicalNumberPower (1/2)).mem_graph_iff.mpr
  refine ⟨v,rfl,?_⟩
  apply Lp.ext
  filter_upwards [bochnerDiagonal_coordinates (volume : Measure Spatial.EuclideanSpace3) Sector
    (numberPowerCoefficient (1/2)) v,hc] with x hx hy
  apply lp.ext
  funext n
  exact (hx n).trans (hy n).symm

theorem numberGraphInclude_physical_identity
    (u : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    numberGraphIncludeL2 (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)
      ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u) =
        (show (physicalShiftedNumberPower (1/2)).domain from u).val := by
  have h := numberGraphBochnerUnitary_inclusion (volume : Measure Spatial.EuclideanSpace3) Sector
    (1/2) (by norm_num)
    ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- Sharp full-space annihilation estimate, with the actual unscaled
physical Nhalf action and no ambient-norm term substituted for it. -/
theorem configurationWeightedFullAnnihilation_sharp (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C)
    (u : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    ∃ hN : (show (physicalShiftedNumberPower (1/2)).domain from u).val ∈ (physicalNumberPower (1/2)).domain,
      ‖configurationWeightedFullAnnihilation m hm hr hb hp g hg hG u‖ ≤
        (C*r) * ‖physicalNumberPower (1/2) ⟨(show (physicalShiftedNumberPower (1/2)).domain from u).val,hN⟩‖ := by
  let G := (numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u
  have hgraph := numberGraphInclude_numberHalf_graph G
  rw [numberGraphInclude_physical_identity] at hgraph
  have hN := (physicalNumberPower (1/2)).mem_domain_of_mem_graph hgraph
  refine ⟨hN,?_⟩
  have he : physicalNumberPower (1/2) ⟨(show (physicalShiftedNumberPower (1/2)).domain from u).val,hN⟩ =
      numberHalfMap.compLp G := (physicalNumberPower (1/2)).mem_graph_snd_inj
    ((physicalNumberPower (1/2)).mem_graph ⟨_,hN⟩) hgraph rfl
  rw [he]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [configurationWeightedFullAnnihilation_ae m hm hr hb hp g hg hG u,
    numberHalfMap.coeFn_compLp G,hG] with x hx hn hbound
  rw [hx,hn]
  have h := configurationWeightedAnnihilation_norm m hm hr hb hp (g x) (numberHalfWeightedInput (G x))
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hr)
    (norm_nonneg (numberHalfMap (G x))))

/-- Sharp creation estimate in the actual physical (N+1)half norm. -/
theorem configurationWeightedFullCreation_sharp (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C)
    (u : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    ‖configurationWeightedFullCreation m hm hr hb hp g hg hG u‖ ≤
      (C*r) * ‖physicalShiftedNumberPower (1/2) (show (physicalShiftedNumberPower (1/2)).domain from u)‖ := by
  have h := numberGraphFieldFamilyValue_bound
    (fun x => configurationWeightedCreationHalfMap m hm hr hb hp (g x))
    (configurationWeightedCreationFamily_measurable m hm hr hb hp g hg)
    (configurationWeightedCreationFamily_bound m hm hr hb hp g hG)
    ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u)
  have hn : ‖u‖ = ‖physicalShiftedNumberPower (1/2) (show (physicalShiftedNumberPower (1/2)).domain from u)‖ := by
    rw [Spatial.HilbertSpace.weightedDomain_norm]
    rfl
  rw [LinearIsometryEquiv.norm_map,hn] at h
  exact h

end Spatial.Bosons

end
end

section

/-! Closure of the weighted-domain interfaces: original physical number
half domain, full-space pairing, and independence of measurable family
representatives. These remain statements on the original carriers. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

/-- The original physical number form domain and its shifted complete
number graph have exactly the same underlying vectors. -/
theorem physicalNumberHalf_domain_eq_shifted :
    (physicalNumberPower (1/2)).domain = (physicalShiftedNumberPower (1/2)).domain := by
  rw [physicalNumberPower_domain_map,physicalShiftedNumberPower_domain_map]
  change (numberPower ElectronSector (1/2)).domain.map electronBosonUnitary.toLinearMap =
    (shiftedNumberPower ElectronSector (1/2)).domain.map electronBosonUnitary.toLinearMap
  rw [numberPower_domain_eq ElectronSector (1/2) (by norm_num)]

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem configurationWeightedHalfMap_pairing (g : OneBoson) (s t : PhononNumberFormGraph) :
    ⟪configurationWeightedCreationHalfMap m hm hr hb hp g s,numberDomainEmbedding (1/2) (by norm_num) t⟫_ℂ =
      ⟪numberDomainEmbedding (1/2) (by norm_num) s,configurationWeightedAnnihilationHalfMap m hm hr hb hp g t⟫_ℂ := by
  let cs : (configurationWeightedCreation m hm hb hp g).domain :=
    ⟨(show (shiftedNumberPower Sector (1/2)).domain from s).val,
      configurationWeightedCreation_mem m hm hr hb hp g (show (shiftedNumberPower Sector (1/2)).domain from s)⟩
  let annInput : (configurationWeightedAnnihilation m hm hb hp g).domain :=
    ⟨(numberHalfWeightedInput t).val,configurationWeightedAnnihilation_mem m hm hr hb hp g (numberHalfWeightedInput t)⟩
  have h := configurationWeighted_pairing m hm hb hp g cs annInput
  change ⟪configurationWeightedCreationHalfMap m hm hr hb hp g s,numberDomainEmbedding (1/2) (by norm_num) t⟫_ℂ =
    ⟪cs.val,configurationWeightedAnnihilationHalfMap m hm hr hb hp g t⟫_ℂ at h
  have hs : cs.val = numberDomainEmbedding (1/2) (by norm_num) s := by
    rw [numberDomainEmbedding_apply]
    rfl
  rw [hs] at h
  exact h

private theorem physicalNumberGraph_inclusion_ae
    (u : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    (show (physicalShiftedNumberPower (1/2)).domain from u).val =ᵐ[volume]
      (fun x => numberDomainEmbedding (1/2) (by norm_num)
        ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u x)) := by
  let G := (numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)).symm u
  have h := (numberDomainInclusion Sector (1/2) (by norm_num)).coeFn_compLp G
  change numberGraphIncludeL2 (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) G =ᵐ[volume]
    (fun x => numberDomainInclusion Sector (1/2) (by norm_num) (G x)) at h
  rw [numberGraphInclude_physical_identity] at h
  filter_upwards [h] with x hx
  exact hx.trans (by rw [numberDomainEmbedding_apply,numberDomainInclusion_apply]; rfl)

theorem configurationWeightedFull_pairing (g : Spatial.EuclideanSpace3 → OneBoson)
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C)
    (s t : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    ⟪configurationWeightedFullCreation m hm hr hb hp g hg hG s,
      (show (physicalShiftedNumberPower (1/2)).domain from t).val⟫_ℂ =
    ⟪(show (physicalShiftedNumberPower (1/2)).domain from s).val,
      configurationWeightedFullAnnihilation m hm hr hb hp g hg hG t⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [configurationWeightedFullCreation_ae m hm hr hb hp g hg hG s,
    configurationWeightedFullAnnihilation_ae m hm hr hb hp g hg hG t,
    physicalNumberGraph_inclusion_ae s,physicalNumberGraph_inclusion_ae t] with x hs ht hsi hti
  rw [hs,ht,hsi,hti]
  exact configurationWeightedHalfMap_pairing m hm hr hb hp (g x) _ _

theorem configurationWeightedFullAnnihilation_congr_family
    (g h : Spatial.EuclideanSpace3 → OneBoson) (hg : AEStronglyMeasurable g volume)
    (hh : AEStronglyMeasurable h volume) {C D : ℝ}
    (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (hH : ∀ᵐ x ∂volume, ‖h x‖ ≤ D) (he : g =ᵐ[volume] h) :
    configurationWeightedFullAnnihilation m hm hr hb hp g hg hG =
      configurationWeightedFullAnnihilation m hm hr hb hp h hh hH := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [configurationWeightedFullAnnihilation_ae m hm hr hb hp g hg hG u,
    configurationWeightedFullAnnihilation_ae m hm hr hb hp h hh hH u,he] with x hx hy hgh
  rw [hx,hy,hgh]

theorem configurationWeightedFullCreation_congr_family
    (g h : Spatial.EuclideanSpace3 → OneBoson) (hg : AEStronglyMeasurable g volume)
    (hh : AEStronglyMeasurable h volume) {C D : ℝ}
    (hG : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) (hH : ∀ᵐ x ∂volume, ‖h x‖ ≤ D) (he : g =ᵐ[volume] h) :
    configurationWeightedFullCreation m hm hr hb hp g hg hG =
      configurationWeightedFullCreation m hm hr hb hp h hh hH := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [configurationWeightedFullCreation_ae m hm hr hb hp g hg hG u,
    configurationWeightedFullCreation_ae m hm hr hb hp h hh hH u,he] with x hx hy hgh
  rw [hx,hy,hgh]

end Spatial.Bosons

end
end
