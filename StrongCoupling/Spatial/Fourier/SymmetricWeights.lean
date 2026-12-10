import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.OneParticle
import StrongCoupling.Spatial.Fourier.OperatorGraph

/-!
# Symmetric Weights
-/

section

/-! WeightedGraph: assemble retained weighted-graph records on the canonical Hilbert
sum. The general maximal-multiplier and free weak-domain clauses are added
below as their precise source applications are integrated. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms
section WeightedSum
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  (G : ∀ n, Spatial.HilbertSpace.WeightedGraph (E n) (E n))

/-- Exact weighted-domain record, using the retained maximal partial direct sum. -/
def sumWeightedGraph : Spatial.HilbertSpace.WeightedGraph (lp E 2) (lp E 2) where
  domain := (Spatial.Bosons.operatorSum E (sectorWeightPartial G)).domain
  embedding := sumGraphEmbedding G
  embedding_injective := sumGraphEmbedding_injective G
  embedding_norm_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖Spatial.HilbertSpace.diagonalLinear (fun n => (G n).embedding)
      (fun n => (G n).embedding_norm_le) x‖ ≤ 1 * ‖x‖
    exact Spatial.HilbertSpace.diagonal_norm_bound (fun n => (G n).embedding) zero_le_one
      (fun n => (G n).embedding_norm_le) x
  embedding_dense := sumGraphEmbedding_dense G
  product := (Spatial.Bosons.operatorSum E (sectorWeightPartial G)).toFun
  embedding_mem := fun x => (sumGraphEmbedding_range G).subset ⟨x, rfl⟩
  product_embedding := by
    intro x
    have hg : (sumGraphEmbedding G x, x) ∈
        (Spatial.Bosons.operatorSum E (sectorWeightPartial G)).graph := by
      rw [Spatial.Bosons.operatorSum_graph_iff]
      intro n
      have h := (sectorWeightPartial G n).mem_graph
        ⟨(G n).embedding (x n), (G n).embedding_mem (x n)⟩
      rw [sectorWeight_embedding] at h
      exact h
    exact (Spatial.Bosons.operatorSum E (sectorWeightPartial G)).mem_graph_snd_inj
      ((Spatial.Bosons.operatorSum E (sectorWeightPartial G)).mem_graph _) hg rfl
  embedding_product := by
    intro u
    apply lp.ext
    funext n
    change (G n).embedding (Spatial.Bosons.operatorSum E (sectorWeightPartial G) u n) = (u : lp E 2) n
    rw [← Spatial.Bosons.operatorSum_apply_component]
    exact (G n).embedding_product _

/-- The physical weighted domain carries the product norm, inherited through
an actual onto isometry, rather than the ambient subtype norm. -/
def weightedSumCoordinates :
    Spatial.HilbertSpace.WeightedDomain (sumWeightedGraph G) ≃ₗᵢ[ℂ] lp E 2 :=
  Spatial.HilbertSpace.weightedDomainIsometry (sumWeightedGraph G)

example [∀ n, CompleteSpace (E n)] :
    CompleteSpace (Spatial.HilbertSpace.WeightedDomain (sumWeightedGraph G)) := inferInstance

theorem weightedSum_norm_sq (u : Spatial.HilbertSpace.WeightedDomain (sumWeightedGraph G)) :
    ‖u‖ ^ 2 = ∑' n, ‖Spatial.Bosons.operatorSum E (sectorWeightPartial G)
      (show (sumWeightedGraph G).domain from u) n‖ ^ 2 := by
  rw [Spatial.HilbertSpace.weightedDomain_norm]
  exact Spatial.Analysis.lp_norm_sq _
end WeightedSum

theorem energyEmbedding_product (P : Spatial.EuclideanSpace3) (u : (energyWeightOperator P).domain) :
    energyEmbedding P ((energyCoordinates P).symm (energyWeightOperator P u)) = (u : Spatial.Bosons.BosonicFockSpace) := by
  apply lp.ext
  funext n
  change sectorEnergyEmbedding P n
    (energyCoordinates P ((energyCoordinates P).symm (energyWeightOperator P u)) n) = (u : Spatial.Bosons.BosonicFockSpace) n
  rw [LinearIsometryEquiv.apply_symm_apply]
  have he := Spatial.Bosons.operatorSum_apply_component Spatial.Bosons.Sector (sectorEnergyWeightOperator P) u n
  change sectorEnergyWeightOperator P n
    (Spatial.Bosons.operatorSumInput Spatial.Bosons.Sector (sectorEnergyWeightOperator P) u n) = energyWeightOperator P u n at he
  rw [← he]
  exact sectorEnergyEmbedding_weight P n _

/-- The accepted energy construction is a complete physical weighted domain
with its actual maximal weight-multiplication operator. -/
def energyWeightedGraph (P : Spatial.EuclideanSpace3) : Spatial.HilbertSpace.WeightedGraph Spatial.Bosons.BosonicFockSpace (EnergySpace P) where
  domain := (energyWeightOperator P).domain
  embedding := energyEmbedding P
  embedding_injective := energyEmbedding_injective P
  embedding_norm_le := energyEmbedding_opNorm P
  embedding_dense := energyEmbedding_dense P
  product := (energyCoordinates P).symm.toLinearMap.comp (energyWeightOperator P).toFun
  embedding_mem := energyEmbedding_mem_domain P
  product_embedding := by
    intro x
    apply energyEmbedding_injective P
    change energyEmbedding P ((energyCoordinates P).symm
      (energyWeightOperator P ⟨energyEmbedding P x, energyEmbedding_mem_domain P x⟩)) = energyEmbedding P x
    exact energyEmbedding_product P _
  embedding_product := energyEmbedding_product P

section MaximalMultiplication
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem realMultiplier_graph_ae_iff (m : X → ℝ) (u v : Lp ℂ 2 μ) :
    (u,v) ∈ (Spatial.Analysis.realMultiplier m μ).graph ↔
      (fun x => (m x : ℂ) • u x) =ᵐ[μ] v := by
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := (Spatial.Analysis.realMultiplier m μ).mem_graph_iff.mp h
    simpa only [hw, hv] using Spatial.Analysis.realMultiplier_ae m w
  · intro h
    let w : (Spatial.Analysis.realMultiplier m μ).domain := ⟨u, ⟨v,h⟩⟩
    apply (Spatial.Analysis.realMultiplier m μ).mem_graph_iff.mpr
    refine ⟨w, rfl, ?_⟩
    apply Lp.ext
    exact (Spatial.Analysis.realMultiplier_ae m w).symm.trans h
end MaximalMultiplication

theorem freeFiberOperator_graph_ae_iff (P : Spatial.EuclideanSpace3) (u v : Spatial.Bosons.BosonicFockSpace) :
    (u,v) ∈ (freeFiberOperator P).graph ↔
      ∀ n, (fun k => (freeSymbol P n k : ℂ) • physicalSector n (u n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
        physicalSector n (v n) := by
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := (freeFiberOperator P).mem_graph_iff.mp h
    simpa only [hw, hv] using freeFiberOperator_ae P w
  · intro h
    obtain ⟨hu, hv⟩ := (freeFiberOperator_domain_action_iff P u v).mpr h
    exact (freeFiberOperator P).mem_graph_iff.mpr ⟨⟨u,hu⟩, rfl, hv⟩

theorem freeFiberOperator_closed (P : Spatial.EuclideanSpace3) : (freeFiberOperator P).IsClosed := by
  change IsClosed ((freeFiberOperator P).graph : Set (Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace))
  have he : ((freeFiberOperator P).graph : Set (Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace)) =
      ⋂ n, (fun p : Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace =>
        (physicalSector n (p.1 n), physicalSector n (p.2 n))) ⁻¹'
          ((Spatial.Analysis.realMultiplier (H := ℂ) (freeSymbol P n) (Spatial.Bosons.sectorMeasure n)).graph :
            Set (Spatial.Bosons.AmbientSector n × Spatial.Bosons.AmbientSector n)) := by
    ext p
    rcases p with ⟨u,v⟩
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact (freeFiberOperator_graph_ae_iff P u v).trans
      (forall_congr' (fun n => (realMultiplier_graph_ae_iff _ _ _).symm))
  rw [he]
  apply isClosed_iInter
  intro n
  have hc : Continuous (fun p : Spatial.Bosons.BosonicFockSpace × Spatial.Bosons.BosonicFockSpace =>
      (physicalSector n (p.1 n), physicalSector n (p.2 n))) :=
    ((physicalSector n).continuous.comp
      ((lp.evalCLM ℂ Spatial.Bosons.Sector 2 n).continuous.comp continuous_fst)).prodMk
        ((physicalSector n).continuous.comp
          ((lp.evalCLM ℂ Spatial.Bosons.Sector 2 n).continuous.comp continuous_snd))
  exact (Spatial.Analysis.realMultiplier_closed (μ := Spatial.Bosons.sectorMeasure n)
    (H := ℂ) (freeSymbol_measurable P n)).preimage hc

theorem freeFiberOperator_dense (P : Spatial.EuclideanSpace3) :
    Dense ((freeFiberOperator P).domain : Set Spatial.Bosons.BosonicFockSpace) := by
  change Dense ((graphWeightOperator P).domain : Set Spatial.Bosons.BosonicFockSpace)
  rw [← graphEmbedding_range P]
  exact graphEmbedding_dense P

end SpatialInteraction

end
end

section

/-! WeightedGraph's arbitrary finite measurable symmetric weights, on the original
scalar-vacuum Spatial carrier. Complete physical domains use the retained product norm. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

def scalarWeightGraph (c : ℝ) (hc : 1 ≤ c) : Spatial.HilbertSpace.WeightedGraph ℂ ℂ where
  domain := ⊤
  embedding := ((c⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  embedding_injective := by
    intro x y h
    change ((c⁻¹ : ℝ) : ℂ) * x = ((c⁻¹ : ℝ) : ℂ) * y at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero
      (ne_of_gt (zero_lt_one.trans_le hc)))) h
  embedding_norm_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖((c⁻¹ : ℝ) : ℂ) • z‖ ≤ 1 * ‖z‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hc))]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hc) (norm_nonneg z)
  embedding_dense := by
    apply Function.Surjective.denseRange
    intro z
    refine ⟨(c : ℂ) * z, ?_⟩
    change ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le hc))]
    simp
  product :=
    { toFun := fun z => (c : ℂ) * (z : ℂ)
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp [smul_eq_mul]; ring }
  embedding_mem := fun _ => Submodule.mem_top
  product_embedding := by
    intro z
    change (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hc))]
    simp
  embedding_product := by
    intro z
    change ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * (z : ℂ)) = (z : ℂ)
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le hc))]
    simp

section ArbitraryWeights
variable (w : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
  (hw : ∀ n, Measurable (w n)) (hw1 : ∀ n k, 1 ≤ w n k)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, w n (fun i => k (τ i)) = w n k)

def fockWeightInvariant (n : ℕ) : Spatial.HilbertSpace.WeightInvariant (Spatial.Bosons.symmetricSector n) (hw n) (hw1 n) :=
  Spatial.HilbertSpace.weightInvariant_of_functional (hw1 n)
    (symmetricWeight_functionalInvariant n (hw n) (hp n))

def fockWeightSectorGraph : ∀ n, Spatial.HilbertSpace.WeightedGraph (Spatial.Bosons.Sector n) (Spatial.Bosons.Sector n)
  | 0 => scalarWeightGraph (w 0 0) (hw1 0 0)
  | n+1 => Spatial.HilbertSpace.restrictedWeightedGraph (fockWeightInvariant w hw hw1 hp (n+1))

def fockWeightedGraph : Spatial.HilbertSpace.WeightedGraph Spatial.Bosons.BosonicFockSpace Spatial.Bosons.BosonicFockSpace :=
  sumWeightedGraph (fockWeightSectorGraph w hw hw1 hp)

def fockWeightedCoordinates :
    Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp) ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace :=
  Spatial.HilbertSpace.weightedDomainIsometry (fockWeightedGraph w hw hw1 hp)

example : CompleteSpace (Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp)) := inferInstance

theorem fockSectorWeightProduct_ae (n : ℕ) (u : (fockWeightSectorGraph w hw hw1 hp n).domain) :
    (fun k => (w n k : ℂ) • physicalSector n (u : Spatial.Bosons.Sector n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
      physicalSector n ((fockWeightSectorGraph w hw hw1 hp n).product u) := by
  cases n with
  | zero =>
    change (⊤ : Submodule ℂ ℂ) at u
    filter_upwards [Spatial.Bosons.vacuumAdapter_ae (u : ℂ),
      Spatial.Bosons.vacuumAdapter_ae ((fockWeightSectorGraph w hw hw1 hp 0).product u)] with k hu hv
    change (w 0 k : ℂ) * Spatial.Bosons.vacuumAdapterIsometry (u : ℂ) k =
      Spatial.Bosons.vacuumAdapterIsometry ((fockWeightSectorGraph w hw hw1 hp 0).product u) k
    rw [hu, hv, show k = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact Spatial.Analysis.realMultiplier_ae (w (n+1))
      (Spatial.HilbertSpace.restrictedWeightInput (Spatial.Bosons.symmetricSector (n+1)) (w (n+1)) u)

theorem fockSectorWeightProduct_norm_sq (n : ℕ) (u : (fockWeightSectorGraph w hw hw1 hp n).domain) :
    ‖(fockWeightSectorGraph w hw hw1 hp n).product u‖ ^ 2 =
      ∫ k, (w n k)^2 * ‖physicalSector n (u : Spatial.Bosons.Sector n) k‖^2 ∂Spatial.Bosons.sectorMeasure n := by
  rw [← (physicalSector n).norm_map ((fockWeightSectorGraph w hw hw1 hp n).product u),
    Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [fockSectorWeightProduct_ae w hw hw1 hp n u] with k hk
  rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem fockSectorWeightProduct_graph_iff (n : ℕ) (u v : Spatial.Bosons.Sector n) :
    (u,v) ∈ (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp) n).graph ↔
      (fun k => (w n k : ℂ) • physicalSector n u k) =ᵐ[Spatial.Bosons.sectorMeasure n]
        physicalSector n v := by
  constructor
  · intro h
    obtain ⟨a, ha, hv⟩ := (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp) n).mem_graph_iff.mp h
    change (fockWeightSectorGraph w hw hw1 hp n).product a = v at hv
    simpa only [ha, hv] using fockSectorWeightProduct_ae w hw hw1 hp n a
  · intro h
    have hu : u ∈ (fockWeightSectorGraph w hw hw1 hp n).domain := by
      cases n with
      | zero =>
        change (show ℂ from u) ∈ (⊤ : Submodule ℂ ℂ)
        exact Submodule.mem_top
      | succ n => exact ⟨physicalSector (n+1) v, h⟩
    have hv : (fockWeightSectorGraph w hw hw1 hp n).product ⟨u,hu⟩ = v := by
      apply (physicalSector n).injective
      apply Lp.ext
      exact (fockSectorWeightProduct_ae w hw hw1 hp n ⟨u,hu⟩).symm.trans h
    exact (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp) n).mem_graph_iff.mpr
      ⟨⟨u,hu⟩,rfl,hv⟩

/-- Exact physical domain: the weighted products must be the coordinates of
one actual square-summable Fock vector. -/
theorem fockWeightedDomain_iff (u : Spatial.Bosons.BosonicFockSpace) :
    u ∈ (fockWeightedGraph w hw hw1 hp).domain ↔
      ∃ v : Spatial.Bosons.BosonicFockSpace, ∀ n,
        (fun k => (w n k : ℂ) • physicalSector n (u n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
          physicalSector n (v n) := by
  rw [show (fockWeightedGraph w hw hw1 hp).domain =
    (Spatial.Bosons.operatorSum Spatial.Bosons.Sector (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp))).domain from rfl,
    Spatial.Bosons.operatorSum_domain_iff]
  exact exists_congr (fun v => forall_congr' (fun n => fockSectorWeightProduct_graph_iff w hw hw1 hp n _ _))

theorem fockSectorWeightProduct_inner (n : ℕ)
    (u v : (fockWeightSectorGraph w hw hw1 hp n).domain) :
    ⟪(fockWeightSectorGraph w hw hw1 hp n).product u,
      (fockWeightSectorGraph w hw hw1 hp n).product v⟫_ℂ =
      ∫ k, ((w n k * w n k : ℝ) : ℂ) *
        ⟪physicalSector n (u : Spatial.Bosons.Sector n) k,physicalSector n (v : Spatial.Bosons.Sector n) k⟫_ℂ
          ∂Spatial.Bosons.sectorMeasure n := by
  rw [← (physicalSector n).inner_map_map
    ((fockWeightSectorGraph w hw hw1 hp n).product u)
    ((fockWeightSectorGraph w hw hw1 hp n).product v), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fockSectorWeightProduct_ae w hw hw1 hp n u,
    fockSectorWeightProduct_ae w hw hw1 hp n v] with k hu hv
  rw [← hu, ← hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [Complex.ofReal_mul]
  ring

def weightedFockValue (u : Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp)) : Spatial.Bosons.BosonicFockSpace :=
  ((show (fockWeightedGraph w hw hw1 hp).domain from u) : Spatial.Bosons.BosonicFockSpace)

theorem fockWeighted_sector_norm_sq
    (u : Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp)) (n : ℕ) :
    ‖Spatial.Bosons.operatorSum Spatial.Bosons.Sector
      (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp))
        (show (fockWeightedGraph w hw hw1 hp).domain from u) n‖ ^ 2 =
      ∫ k, (w n k)^2 * ‖physicalSector n (weightedFockValue w hw hw1 hp u n) k‖^2
        ∂Spatial.Bosons.sectorMeasure n := by
  let a : (fockWeightedGraph w hw hw1 hp).domain := u
  let s := Spatial.Bosons.operatorSumInput Spatial.Bosons.Sector
    (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp)) a n
  have he := Spatial.Bosons.operatorSum_apply_component Spatial.Bosons.Sector
    (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp)) a n
  change (fockWeightSectorGraph w hw hw1 hp n).product s =
    Spatial.Bosons.operatorSum Spatial.Bosons.Sector
      (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp)) a n at he
  change ‖Spatial.Bosons.operatorSum Spatial.Bosons.Sector
    (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp)) a n‖^2 = _
  rw [← he]
  exact fockSectorWeightProduct_norm_sq w hw hw1 hp n s

theorem fockWeighted_norm_sq
    (u : Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp)) :
    ‖u‖^2 = ∑' n, ∫ k, (w n k)^2 * ‖physicalSector n (weightedFockValue w hw hw1 hp u n) k‖^2
      ∂Spatial.Bosons.sectorMeasure n := by
  have h := weightedSum_norm_sq (fockWeightSectorGraph w hw hw1 hp) u
  exact h.trans (tsum_congr (fockWeighted_sector_norm_sq w hw hw1 hp u))

theorem fockWeighted_integrals_summable
    (u : Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp)) :
    Summable (fun n => ∫ k, (w n k)^2 * ‖physicalSector n (weightedFockValue w hw hw1 hp u n) k‖^2
      ∂Spatial.Bosons.sectorMeasure n) := by
  have h := (Spatial.Analysis.memℓp_two_iff_sq _).mp
    (Spatial.Bosons.operatorSum Spatial.Bosons.Sector
      (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp))
        (show (fockWeightedGraph w hw hw1 hp).domain from u)).property
  exact h.congr (fockWeighted_sector_norm_sq w hw hw1 hp u)

theorem fockWeighted_inner
    (u v : Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp)) :
    ⟪u,v⟫_ℂ = ∑' n, ∫ k, ((w n k * w n k : ℝ) : ℂ) *
      ⟪physicalSector n (weightedFockValue w hw hw1 hp u n) k,
        physicalSector n (weightedFockValue w hw hw1 hp v n) k⟫_ℂ ∂Spatial.Bosons.sectorMeasure n := by
  let a : (fockWeightedGraph w hw hw1 hp).domain := u
  let b : (fockWeightedGraph w hw hw1 hp).domain := v
  let A := Spatial.Bosons.operatorSum Spatial.Bosons.Sector (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp))
  change ⟪A a,A b⟫_ℂ = _
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  let s := Spatial.Bosons.operatorSumInput Spatial.Bosons.Sector
    (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp)) a n
  let t := Spatial.Bosons.operatorSumInput Spatial.Bosons.Sector
    (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp)) b n
  have hu := Spatial.Bosons.operatorSum_apply_component Spatial.Bosons.Sector
    (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp)) a n
  have hv := Spatial.Bosons.operatorSum_apply_component Spatial.Bosons.Sector
    (sectorWeightPartial (fockWeightSectorGraph w hw hw1 hp)) b n
  change (fockWeightSectorGraph w hw hw1 hp n).product s = A a n at hu
  change (fockWeightSectorGraph w hw hw1 hp n).product t = A b n at hv
  rw [← hu, ← hv]
  exact fockSectorWeightProduct_inner w hw hw1 hp n s t

def fockWeightedInclusion :
    Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp) →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (fockWeightedGraph w hw hw1 hp).embedding.comp
    (fockWeightedCoordinates w hw hw1 hp).toLinearIsometry.toContinuousLinearMap

theorem fockWeightedInclusion_apply
    (u : Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp)) :
    fockWeightedInclusion w hw hw1 hp u = weightedFockValue w hw hw1 hp u :=
  Spatial.HilbertSpace.weightedDomain_embedding (fockWeightedGraph w hw hw1 hp) u

theorem fockWeightedInclusion_norm_le
    (u : Spatial.HilbertSpace.WeightedDomain (fockWeightedGraph w hw hw1 hp)) :
    ‖fockWeightedInclusion w hw hw1 hp u‖ ≤ ‖u‖ := by
  let G := fockWeightedGraph w hw hw1 hp
  have h := (G.embedding.le_opNorm ((fockWeightedCoordinates w hw hw1 hp) u)).trans
    (mul_le_mul_of_nonneg_right G.embedding_norm_le (norm_nonneg _))
  rw [one_mul, LinearIsometryEquiv.norm_map] at h
  exact h

theorem fockWeightedInclusion_injective : Function.Injective (fockWeightedInclusion w hw hw1 hp) := by
  intro u v h
  apply (fockWeightedCoordinates w hw hw1 hp).injective
  apply (fockWeightedGraph w hw hw1 hp).embedding_injective
  exact h

theorem fockWeightedInclusion_dense : DenseRange (fockWeightedInclusion w hw hw1 hp) := by
  let G := fockWeightedGraph w hw hw1 hp
  have hr : Set.range (fockWeightedInclusion w hw hw1 hp) = Set.range G.embedding := by
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨fockWeightedCoordinates w hw hw1 hp x,rfl⟩
    · rintro ⟨x,rfl⟩
      refine ⟨(fockWeightedCoordinates w hw hw1 hp).symm x,?_⟩
      change G.embedding ((fockWeightedCoordinates w hw hw1 hp)
        ((fockWeightedCoordinates w hw hw1 hp).symm x)) = G.embedding x
      rw [LinearIsometryEquiv.apply_symm_apply]
  change Dense (Set.range (fockWeightedInclusion w hw hw1 hp))
  rw [hr]
  exact G.embedding_dense

end ArbitraryWeights
end SpatialInteraction

end
end
