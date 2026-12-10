import StrongCoupling.Spatial.Analysis.SeriesDomination
import StrongCoupling.Spatial.Fourier.RealMultiplierPhase
import StrongCoupling.Spatial.Fourier.SymmetricWeights
import StrongCoupling.Spatial.Fourier.Weights

/-!
# Phonon Momentum
-/

section

/-! WeightedGraph's maximal real multiplication graph on the canonical symmetric Fock
carrier, assembled by preimages of the retained scalar multiplier graphs. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

def physicalSectorMap (n : ℕ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.AmbientSector n :=
  (physicalSector n).toContinuousLinearMap.comp (lp.evalCLM ℂ Spatial.Bosons.Sector 2 n)

def fockMultiplierGraph (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) :
    Submodule ℂ (Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace) :=
  ⨅ n, ((Spatial.Analysis.realMultiplier (H := ℂ) (m n) (Spatial.Bosons.sectorMeasure n)).graph).comap
    ((physicalSectorMap n).toLinearMap.prodMap (physicalSectorMap n).toLinearMap)

theorem fockMultiplierGraph_iff (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (u v : Spatial.Bosons.BosonicFockSpace) :
    (u,v) ∈ fockMultiplierGraph m ↔
      ∀ n, (fun k => (m n k : ℂ) • physicalSector n (u n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
        physicalSector n (v n) := by
  simp only [fockMultiplierGraph, Submodule.mem_iInf, Submodule.mem_comap]
  exact forall_congr' (fun n => realMultiplier_graph_ae_iff _ _ _)

theorem fockMultiplierGraph_single_valued (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (p : Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace) (hp : p ∈ fockMultiplierGraph m) (h0 : p.1 = 0) : p.2 = 0 := by
  have h := (fockMultiplierGraph_iff m p.1 p.2).mp hp
  apply lp.ext
  funext n
  change p.2 n = (0 : Spatial.Bosons.Sector n)
  apply (physicalSector n).injective
  apply Lp.ext
  have hz := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Spatial.Bosons.sectorMeasure n)
  have he : physicalSector n (p.1 n) = 0 := by rw [h0]; exact map_zero (physicalSector n)
  have hout : physicalSector n (0 : Spatial.Bosons.Sector n) = 0 := map_zero _
  have hn := h n
  rw [he] at hn
  rw [hout]
  filter_upwards [hn, hz] with k hk hz
  simp only [Pi.zero_apply] at hz
  rw [hz, smul_zero] at hk
  rw [hz]
  exact hk.symm

def fockRealMultiplier (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) :
    Spatial.Bosons.BosonicFockSpace →ₗ.[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (fockMultiplierGraph m).toLinearPMap

theorem fockRealMultiplier_graph (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) :
    (fockRealMultiplier m).graph = fockMultiplierGraph m :=
  Submodule.toLinearPMap_graph_eq _ (fockMultiplierGraph_single_valued m)

theorem fockRealMultiplier_graph_ae_iff (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (u v : Spatial.Bosons.BosonicFockSpace) :
    (u,v) ∈ (fockRealMultiplier m).graph ↔
      ∀ n, (fun k => (m n k : ℂ) • physicalSector n (u n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
        physicalSector n (v n) := by
  rw [fockRealMultiplier_graph]
  exact fockMultiplierGraph_iff m u v

theorem fockRealMultiplier_domain_iff (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (u : Spatial.Bosons.BosonicFockSpace) :
    u ∈ (fockRealMultiplier m).domain ↔ ∃ v : Spatial.Bosons.BosonicFockSpace,
      ∀ n, (fun k => (m n k : ℂ) • physicalSector n (u n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
        physicalSector n (v n) := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun v => fockRealMultiplier_graph_ae_iff m u v)

theorem fockRealMultiplier_closed (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (hm : ∀ n, Measurable (m n)) : (fockRealMultiplier m).IsClosed := by
  change IsClosed ((fockRealMultiplier m).graph : Set (Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace))
  have he : ((fockRealMultiplier m).graph : Set (Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace)) =
      ⋂ n, (fun p : Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace =>
        (physicalSectorMap n p.1, physicalSectorMap n p.2)) ⁻¹'
          ((Spatial.Analysis.realMultiplier (H := ℂ) (m n) (Spatial.Bosons.sectorMeasure n)).graph :
            Set (Spatial.Bosons.AmbientSector n × Spatial.Bosons.AmbientSector n)) := by
    ext p
    rcases p with ⟨u,v⟩
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact (fockRealMultiplier_graph_ae_iff m u v).trans
      (forall_congr' (fun n => (realMultiplier_graph_ae_iff _ _ _).symm))
  rw [he]
  apply isClosed_iInter
  intro n
  exact (Spatial.Analysis.realMultiplier_closed (H := ℂ) (μ := Spatial.Bosons.sectorMeasure n) (hm n)).preimage
    (((physicalSectorMap n).continuous.comp continuous_fst).prodMk
      ((physicalSectorMap n).continuous.comp continuous_snd))

section SymmetricSymbols
variable (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
  (hm : ∀ n, Measurable (m n))
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)

def fockGraphSymbolWeight (n : ℕ) : Spatial.Bosons.Coordinates n → ℝ :=
  Spatial.HilbertSpace.multiplierGraphWeight (m n)

include hm in
theorem fockGraphSymbolWeight_measurable (n : ℕ) : Measurable (fockGraphSymbolWeight m n) :=
  Spatial.HilbertSpace.multiplierGraphWeight_measurable (hm n)

theorem fockGraphSymbolWeight_lower (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    1 ≤ fockGraphSymbolWeight m n k := Spatial.HilbertSpace.multiplierGraphWeight_lower (m n) k

include hp in
theorem fockGraphSymbolWeight_permutation (n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Spatial.Bosons.Coordinates n) :
    fockGraphSymbolWeight m n (fun i => k (τ i)) = fockGraphSymbolWeight m n k := by
  unfold fockGraphSymbolWeight Spatial.HilbertSpace.multiplierGraphWeight
  rw [hp n τ k]

def fockSymbolWeightedGraph : Spatial.HilbertSpace.WeightedGraph Spatial.Bosons.BosonicFockSpace Spatial.Bosons.BosonicFockSpace :=
  fockWeightedGraph (fockGraphSymbolWeight m) (fockGraphSymbolWeight_measurable m hm)
    (fockGraphSymbolWeight_lower m) (fockGraphSymbolWeight_permutation m hp)

def sectorNormalizedSymbol : ∀ n, Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n
  | 0 => normalizedFreeFunction (m 0 0) • ContinuousLinearMap.id ℂ ℂ
  | n+1 => boundedSymmetricMultiplier (n+1) (normalizedFreeFunction ∘ m (n+1))
      (normalizedFreeFunction_measurable.comp (hm (n+1)))
      (fun k => normalizedFreeFunction_bound (m (n+1) k))
      (fun τ k => congrArg normalizedFreeFunction (hp (n+1) τ k))

theorem sectorNormalizedSymbol_norm (n : ℕ) : ‖sectorNormalizedSymbol m hm hp n‖ ≤ 1 := by
  cases n with
  | zero =>
    change ‖normalizedFreeFunction (m 0 0) • ContinuousLinearMap.id ℂ ℂ‖ ≤ _
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact normalizedFreeFunction_bound _
  | succ n =>
    exact boundedSymmetricMultiplier_norm (n+1) (normalizedFreeFunction ∘ m (n+1))
      (normalizedFreeFunction_measurable.comp (hm (n+1))) zero_le_one
      (fun k => normalizedFreeFunction_bound (m (n+1) k))
      (fun τ k => congrArg normalizedFreeFunction (hp (n+1) τ k))

theorem sectorNormalizedSymbol_ae (n : ℕ) (u : Spatial.Bosons.Sector n) :
    (fun k => normalizedFreeFunction (m n k) • physicalSector n u k) =ᵐ[Spatial.Bosons.sectorMeasure n]
      physicalSector n (sectorNormalizedSymbol m hm hp n u) := by
  cases n with
  | zero =>
    filter_upwards [Spatial.Bosons.vacuumAdapter_ae u,
      Spatial.Bosons.vacuumAdapter_ae (sectorNormalizedSymbol m hm hp 0 u)] with k hu hv
    change normalizedFreeFunction (m 0 k) * Spatial.Bosons.vacuumAdapterIsometry u k =
      Spatial.Bosons.vacuumAdapterIsometry (sectorNormalizedSymbol m hm hp 0 u) k
    rw [hu, hv, show k = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact boundedSymmetricMultiplier_ae (n+1) (normalizedFreeFunction ∘ m (n+1))
      (normalizedFreeFunction_measurable.comp (hm (n+1)))
      (fun k => normalizedFreeFunction_bound (m (n+1) k))
      (fun τ k => congrArg normalizedFreeFunction (hp (n+1) τ k)) u

def fockNormalizedAction : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  Spatial.HilbertSpace.diagonalMap (sectorNormalizedSymbol m hm hp) zero_le_one (sectorNormalizedSymbol_norm m hm hp)

theorem fockRealMultiplier_contains_graphWeight
    (u : (fockSymbolWeightedGraph m hm hp).domain) :
    (u : Spatial.Bosons.BosonicFockSpace) ∈ (fockRealMultiplier m).domain := by
  obtain ⟨z,hz⟩ := (fockWeightedDomain_iff (fockGraphSymbolWeight m)
    (fockGraphSymbolWeight_measurable m hm) (fockGraphSymbolWeight_lower m)
    (fockGraphSymbolWeight_permutation m hp) (u : Spatial.Bosons.BosonicFockSpace)).mp u.property
  apply (fockRealMultiplier m).mem_domain_of_mem_graph (y := fockNormalizedAction m hm hp z)
  apply (fockRealMultiplier_graph_ae_iff m _ _).mpr
  intro n
  change (fun k => (m n k : ℂ) • physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
    physicalSector n (sectorNormalizedSymbol m hm hp n (z n))
  filter_upwards [hz n, sectorNormalizedSymbol_ae m hm hp n (z n)] with k hu hv
  simp only [smul_eq_mul] at hu hv
  rw [← hv, ← hu]
  have hne : fockGraphSymbolWeight m n k ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (fockGraphSymbolWeight_lower m n k))
  have hn : normalizedFreeFunction (m n k) * (fockGraphSymbolWeight m n k : ℂ) = (m n k : ℂ) := by
    change ((m n k / fockGraphSymbolWeight m n k : ℝ) : ℂ) *
      (fockGraphSymbolWeight m n k : ℂ) = (m n k : ℂ)
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hne]
  rw [← mul_assoc, hn]
  simp only [smul_eq_mul]

include hm hp in
theorem fockRealMultiplier_dense : Dense ((fockRealMultiplier m).domain : Set Spatial.Bosons.BosonicFockSpace) := by
  let G := fockSymbolWeightedGraph m hm hp
  have hr : Set.range G.embedding = (G.domain : Set Spatial.Bosons.BosonicFockSpace) := by
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      exact G.embedding_mem x
    · intro hu
      exact ⟨G.product ⟨u,hu⟩,G.embedding_product _⟩
  have hd := G.embedding_dense
  change Dense (Set.range G.embedding) at hd
  rw [hr] at hd
  have hsub : (G.domain : Set Spatial.Bosons.BosonicFockSpace) ⊆ ((fockRealMultiplier m).domain : Set Spatial.Bosons.BosonicFockSpace) :=
    fun u hu => fockRealMultiplier_contains_graphWeight m hm hp ⟨u,hu⟩
  exact hd.mono hsub

end SymmetricSymbols

/-- The earlier free construction is exactly this same maximal multiplication
operator, not a second domain or normalization. -/
theorem freeFiberOperator_eq_fockRealMultiplier (P : Spatial.EuclideanSpace3) :
    freeFiberOperator P = fockRealMultiplier (freeSymbol P) := by
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    rintro ⟨u,v⟩ h
    exact (fockRealMultiplier_graph_ae_iff _ u v).mpr ((freeFiberOperator_graph_ae_iff P u v).mp h)
  · apply LinearPMap.le_of_le_graph
    rintro ⟨u,v⟩ h
    exact (freeFiberOperator_graph_ae_iff P u v).mpr ((fockRealMultiplier_graph_ae_iff _ u v).mp h)

end SpatialInteraction

end
end

section

/-! The spatial total phonon momentum is the unitary transport of the
original SpatialInteraction maximal momentum multiplier, on the original Fock carrier. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}

/-- The two pre-existing sector representatives agree, including the scalar vacuum. -/
@[simp] theorem ordinarySectorKernel_physicalSector (n : ℕ) (u : Sector n) :
    (ordinarySectorKernel n u : AmbientSector n) = SpatialInteraction.physicalSector n u := by
  cases n <;> rfl

/-- Actual spatial total momentum, with precisely the unscaled Fourier symbol. -/
def phononMomentum (b : HilbertBasis J ℂ OneBoson) (j : Fin 3) :
    BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  Spatial.Operators.unitaryTransport (fockPhysicalFourier b)
    (SpatialInteraction.fockRealMultiplier (fun n K => SpatialInteraction.totalMomentum n K j))

theorem phononMomentum_domain (b : HilbertBasis J ℂ OneBoson) (j : Fin 3) (u : BosonicFockSpace) :
    u ∈ (phononMomentum b j).domain ↔
      fockPhysicalFourier b u ∈ (SpatialInteraction.fockRealMultiplier (fun n K => SpatialInteraction.totalMomentum n K j)).domain := Iff.rfl

theorem phononMomentum_fourier_action (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : (phononMomentum b j).domain) :
    fockPhysicalFourier b (phononMomentum b j u) =
      SpatialInteraction.fockRealMultiplier (fun n K => SpatialInteraction.totalMomentum n K j)
        ⟨fockPhysicalFourier b u.val,u.property⟩ :=
  (fockPhysicalFourier b).apply_symm_apply _

theorem phononMomentum_graph_ae_iff (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u v : BosonicFockSpace) :
    (u,v) ∈ (phononMomentum b j).graph ↔ ∀ n,
      (fun K => (SpatialInteraction.totalMomentum n K j : ℂ) • SpatialInteraction.physicalSector n (fockPhysicalFourier b u n) K)
        =ᵐ[sectorMeasure n] SpatialInteraction.physicalSector n (fockPhysicalFourier b v n) := by
  rw [phononMomentum, Spatial.Operators.unitaryTransport_graph_iff]
  exact SpatialInteraction.fockRealMultiplier_graph_ae_iff _ _ _

theorem phononMomentum_closed (b : HilbertBasis J ℂ OneBoson) (j : Fin 3) :
    (phononMomentum b j).IsClosed := by
  apply Spatial.Operators.unitaryTransport_closed
  apply SpatialInteraction.fockRealMultiplier_closed
  intro n
  exact (EuclideanSpace.proj j).continuous.measurable.comp (SpatialInteraction.totalMomentum_measurable n)

/-- The three genuine momentum components on exactly their common original domain. -/
def jointPhononMomentum (b : HilbertBasis J ℂ OneBoson) :
    BosonicFockSpace →ₗ.[ℂ] PiLp 2 (fun _ : Fin 3 => BosonicFockSpace) :=
  Spatial.Operators.jointOperator (phononMomentum b)

theorem jointPhononMomentum_closed (b : HilbertBasis J ℂ OneBoson) :
    (jointPhononMomentum b).IsClosed :=
  Spatial.Operators.jointOperator_closed _ (phononMomentum_closed b)

abbrev PhononMomentumGraph (b : HilbertBasis J ℂ OneBoson) :=
  Spatial.Operators.GraphDomain (jointPhononMomentum b) (jointPhononMomentum_closed b)

theorem phononMomentumGraph_complete (b : HilbertBasis J ℂ OneBoson) : CompleteSpace (PhononMomentumGraph b) :=
  Spatial.Operators.jointOperator_graph_complete _ (phononMomentum_closed b)

/-- Exact original Hilbert graph norm, before any number graph or alpha weight is added. -/
theorem phononMomentumGraph_norm_sq (b : HilbertBasis J ℂ OneBoson) (u : PhononMomentumGraph b) :
    ‖u‖ ^ 2 = ‖Spatial.Operators.graphInclusion (jointPhononMomentum b) (jointPhononMomentum_closed b) u‖ ^ 2 +
      ∑ j : Fin 3, ‖Spatial.Operators.graphAction (jointPhononMomentum b) (jointPhononMomentum_closed b) u j‖ ^ 2 :=
  Spatial.Operators.jointOperator_graph_norm_sq _ (phononMomentum_closed b) u

/-- Calibration against the original Fourier convention; no rescaling of momentum. -/
theorem physicalPhase_coordinate (j : Fin 3) (t : ℝ) (x : Spatial.EuclideanSpace3) :
    Spatial.Analysis.physicalPhase (t • EuclideanSpace.single j (1 : ℝ)) x =
      Spatial.Analysis.realMultiplierPhaseCoefficient t (x j) := by
  unfold Spatial.Analysis.physicalPhase Spatial.Analysis.realMultiplierPhaseCoefficient
  rw [inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial, one_mul]
  congr 1
  push_cast
  ring

/-- The actual Fourier sector extraction, including the vacuum sector. -/
def fourierSectorMap (b : HilbertBasis J ℂ OneBoson) (n : ℕ) :
    BosonicFockSpace →L[ℂ] AmbientSector n :=
  (SpatialInteraction.physicalSectorMap n).comp
    (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap

/-- Difference quotients of the physical translation group on the original Fock space. -/
def phononTranslationSlope (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (t : ℝ) (u : BosonicFockSpace) : BosonicFockSpace :=
  (t : ℂ)⁻¹ • (fockTranslation b (t • EuclideanSpace.single j (1 : ℝ)) u - u)

theorem fourierSectorMap_translation (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (n : ℕ) (t : ℝ) (u : BosonicFockSpace) :
    fourierSectorMap b n (fockTranslation b (t • EuclideanSpace.single j (1 : ℝ)) u) =
      Spatial.Analysis.realMultiplierPhase
        ((EuclideanSpace.proj j).continuous.measurable.comp (SpatialInteraction.totalMomentum_measurable n))
        t (fourierSectorMap b n u) := by
  apply Lp.ext
  have h := fockPhysicalFourier_translation_kernel_ae b
    (t • EuclideanSpace.single j (1 : ℝ)) u n
  simp only [ordinarySectorKernel_physicalSector] at h
  filter_upwards [h, Spatial.Analysis.realMultiplierPhase_ae
    ((EuclideanSpace.proj j).continuous.measurable.comp (SpatialInteraction.totalMomentum_measurable n))
    t (fourierSectorMap b n u)] with K hK hp
  change SpatialInteraction.physicalSector n
    (fockPhysicalFourier b (fockTranslation b (t • EuclideanSpace.single j (1 : ℝ)) u) n) K = _
  rw [hK, hp, physicalPhase_coordinate]
  rfl

theorem fourierSectorMap_translationSlope (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (n : ℕ) (t : ℝ) (u : BosonicFockSpace) :
    fourierSectorMap b n (phononTranslationSlope b j t u) =
      Spatial.Analysis.realMultiplierPhaseSlope
        ((EuclideanSpace.proj j).continuous.measurable.comp (SpatialInteraction.totalMomentum_measurable n))
        t (fourierSectorMap b n u) := by
  simp only [phononTranslationSlope, map_smul, map_sub,
    fourierSectorMap_translation, Spatial.Analysis.realMultiplierPhaseSlope]

/-- A strong translation derivative supplies a genuine global momentum graph
witness. Sectorwise products are identified by the existing scalar theorem. -/
theorem phononTranslationSlope_limit_eq (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u v : BosonicFockSpace)
    (hv : Tendsto (fun t : ℝ => phononTranslationSlope b j t u) (𝓝[≠] 0) (𝓝 v)) :
    ∃ hu : u ∈ (phononMomentum b j).domain,
      v = (-Complex.I) • phononMomentum b j ⟨u,hu⟩ := by
  have hg : (u, Complex.I • v) ∈ (phononMomentum b j).graph := by
    apply (phononMomentum_graph_ae_iff b j u (Complex.I • v)).mpr
    intro n
    let hm := (EuclideanSpace.proj j).continuous.measurable.comp
      (SpatialInteraction.totalMomentum_measurable n)
    have hn := (fourierSectorMap b n).continuous.continuousAt.tendsto.comp hv
    have hn' : Tendsto
        (fun t : ℝ => Spatial.Analysis.realMultiplierPhaseSlope hm t (fourierSectorMap b n u))
        (𝓝[≠] 0) (𝓝 (fourierSectorMap b n v)) := by
      simpa only [Function.comp_def, fourierSectorMap_translationSlope] using hn
    obtain ⟨hu,he⟩ := Spatial.Analysis.realMultiplierPhaseSlope_limit_eq hm
      (fourierSectorMap b n u) (fourierSectorMap b n v) hn'
    let w := Spatial.Analysis.realMultiplier (H := ℂ)
      (fun K => SpatialInteraction.totalMomentum n K j) (sectorMeasure n)
      ⟨fourierSectorMap b n u,hu⟩
    have hi : Complex.I • fourierSectorMap b n v = w := by
      rw [he, smul_smul]
      simp only [mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      rfl
    have heq : fourierSectorMap b n (Complex.I • v) = w := by
      rw [map_smul,hi]
    change (fun K => (SpatialInteraction.totalMomentum n K j : ℂ) •
      fourierSectorMap b n u K) =ᵐ[sectorMeasure n] fourierSectorMap b n (Complex.I • v)
    rw [heq]
    exact Spatial.Analysis.realMultiplier_ae _ ⟨fourierSectorMap b n u,hu⟩
  obtain ⟨w,hw,hval⟩ := (phononMomentum b j).mem_graph_iff.mp hg
  change (w : BosonicFockSpace) = u at hw
  have hu : u ∈ (phononMomentum b j).domain := by
    rw [← hw]
    exact w.property
  refine ⟨hu,?_⟩
  have he : w = ⟨u,hu⟩ := Subtype.ext hw
  rw [he] at hval
  rw [hval,smul_smul]
  simp

/-- On every actual momentum-domain vector the Fourier-sector quotient has
its exact scalar-generator limit and its sharp multiplier bound. -/
theorem phononTranslationSlope_sector_limit (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : (phononMomentum b j).domain) (n : ℕ) :
    Tendsto (fun t : ℝ => fourierSectorMap b n (phononTranslationSlope b j t u.val))
      (𝓝[≠] 0) (𝓝 ((-Complex.I) • fourierSectorMap b n (phononMomentum b j u))) ∧
    ∀ t : ℝ, ‖fourierSectorMap b n (phononTranslationSlope b j t u.val)‖ ≤
      ‖fourierSectorMap b n (phononMomentum b j u)‖ := by
  let hm := (EuclideanSpace.proj j).continuous.measurable.comp
    (SpatialInteraction.totalMomentum_measurable n)
  have hg : (u.val,phononMomentum b j u) ∈ (phononMomentum b j).graph :=
    (phononMomentum b j).mem_graph_iff.mpr ⟨u,rfl,rfl⟩
  have hae := (phononMomentum_graph_ae_iff b j _ _).mp hg n
  let un : (Spatial.Analysis.realMultiplier (H := ℂ)
      (fun K => SpatialInteraction.totalMomentum n K j) (sectorMeasure n)).domain :=
    ⟨fourierSectorMap b n u.val, ⟨fourierSectorMap b n (phononMomentum b j u),hae⟩⟩
  have he : Spatial.Analysis.realMultiplier (H := ℂ)
      (fun K => SpatialInteraction.totalMomentum n K j) (sectorMeasure n) un =
      fourierSectorMap b n (phononMomentum b j u) := by
    apply Lp.ext
    exact (Spatial.Analysis.realMultiplier_ae _ un).symm.trans hae
  constructor
  · have ht := Spatial.Analysis.realMultiplierPhaseSlope_tendsto hm un
    change Tendsto (fun t : ℝ => Spatial.Analysis.realMultiplierPhaseSlope hm t
      (fourierSectorMap b n u.val)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • Spatial.Analysis.realMultiplier (H := ℂ)
        (fun K => SpatialInteraction.totalMomentum n K j) (sectorMeasure n) un)) at ht
    rw [he] at ht
    simpa only [fourierSectorMap_translationSlope] using ht
  · intro t
    rw [fourierSectorMap_translationSlope]
    have hn := Spatial.Analysis.realMultiplierPhaseSlope_norm hm un t
    change ‖Spatial.Analysis.realMultiplierPhaseSlope hm t (fourierSectorMap b n u.val)‖ ≤
      ‖Spatial.Analysis.realMultiplier (H := ℂ)
        (fun K => SpatialInteraction.totalMomentum n K j) (sectorMeasure n) un‖ at hn
    rwa [he] at hn

/-- The full Fock derivative, obtained by a dominated sum of the actual
sector norms, with no completion or finite-sector restriction. -/
theorem phononTranslationSlope_tendsto (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : (phononMomentum b j).domain) :
    Tendsto (fun t : ℝ => phononTranslationSlope b j t u.val) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • phononMomentum b j u)) := by
  let z : ℝ → BosonicFockSpace := fun t => fockPhysicalFourier b (phononTranslationSlope b j t u.val)
  let w : BosonicFockSpace := (-Complex.I) • fockPhysicalFourier b (phononMomentum b j u)
  let c : ℕ → ℝ := fun n => ‖fockPhysicalFourier b (phononMomentum b j u) n‖
  have hc : Summable (fun n => c n ^ 2) :=
    (Spatial.Analysis.memℓp_two_iff_sq _).mp
      (fockPhysicalFourier b (phononMomentum b j u)).property
  have hw (n : ℕ) : ‖w n‖ = c n := by
    change ‖(-Complex.I) • (fockPhysicalFourier b (phononMomentum b j u) n)‖ = c n
    rw [norm_smul]
    simp [c]
  have hz (n : ℕ) : Tendsto (fun t => z t n) (𝓝[≠] 0) (𝓝 (w n)) := by
    apply (SpatialInteraction.physicalSector n).isometry.tendsto_nhds_iff.mpr
    have h := (phononTranslationSlope_sector_limit b j u n).1
    change Tendsto (fun t => SpatialInteraction.physicalSector n (z t n)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • SpatialInteraction.physicalSector n
        (fockPhysicalFourier b (phononMomentum b j u) n))) at h
    have hwval : w n = (-Complex.I) • fockPhysicalFourier b (phononMomentum b j u) n := rfl
    simpa only [Function.comp_def,hwval,map_smul] using h
  have hb (t : ℝ) (n : ℕ) : ‖z t n‖ ≤ c n := by
    have h := (phononTranslationSlope_sector_limit b j u n).2 t
    change ‖SpatialInteraction.physicalSector n (z t n)‖ ≤
      ‖SpatialInteraction.physicalSector n (fockPhysicalFourier b (phononMomentum b j u) n)‖ at h
    simpa only [(SpatialInteraction.physicalSector n).norm_map] using h
  have hd (t : ℝ) (n : ℕ) : ‖z t n - w n‖ ^ 2 ≤ 4 * c n ^ 2 := by
    have hn := (norm_sub_le (z t n) (w n)).trans (add_le_add (hb t n) (hw n).le)
    have hp := norm_nonneg (z t n - w n)
    nlinarith
  have hs : Tendsto (fun t => ∑' n, ‖z t n - w n‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence
      (𝓕 := 𝓝[≠] (0 : ℝ))
      (f := fun t n => ‖z t n - w n‖ ^ 2) (g := fun _ => (0 : ℝ)) (hc.mul_left 4)
      (fun n => by
        have hconst : Tendsto (fun _ : ℝ => w n) (𝓝[≠] 0) (𝓝 (w n)) := tendsto_const_nhds
        simpa only [sub_self,norm_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true] using
          ((hz n).sub hconst).norm.pow 2)
      (Eventually.of_forall (fun t n => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖z t n - w n‖))] using hd t n))
    simpa only [tsum_zero] using h
  have hsq : Tendsto (fun t => ‖z t - w‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [Spatial.Analysis.lp_norm_sq,lp.coeFn_sub,Pi.sub_apply] using hs
  have ht : Tendsto z (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hroot
  have h := (fockPhysicalFourier b).symm.continuous.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def,z,w,map_smul,LinearIsometryEquiv.symm_apply_apply] using h

/-- Exact ambient-Fock difference-quotient characterization of the original
maximal spatial momentum domain. -/
theorem phononTranslationSlope_converges_iff (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : BosonicFockSpace) :
    (∃ v : BosonicFockSpace, Tendsto (fun t : ℝ => phononTranslationSlope b j t u)
      (𝓝[≠] 0) (𝓝 v)) ↔ u ∈ (phononMomentum b j).domain := by
  constructor
  · rintro ⟨v,hv⟩
    exact (phononTranslationSlope_limit_eq b j u v hv).choose
  · intro hu
    exact ⟨(-Complex.I) • phononMomentum b j ⟨u,hu⟩,
      phononTranslationSlope_tendsto b j ⟨u,hu⟩⟩

end Spatial.Bosons

end
end
