import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.HilbertSpace.WeightedGraph
import StrongCoupling.Spatial.Interaction.Fock.OneParticleCoordinates
import StrongCoupling.Spatial.Operators.GraphIntegration

/-!
# Weights
-/

section

/-! Joint graphs of finitely many closed operators on the same ambient
Hilbert space. The domain is the actual intersection, and the graph carrier
is the existing GraphDomain with a finite Hilbert-product target.
-/
noncomputable section
namespace Spatial.Operators
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

/-- The maximal simultaneous domain of the specified partial operators. -/
abbrev jointOperatorDomain (T : ∀ i, E →ₗ.[ℂ] F i) : Submodule ℂ E :=
  ⨅ i, (T i).domain

/-- The simultaneous action with its finite Hilbert-product norm. -/
def jointOperator (T : ∀ i, E →ₗ.[ℂ] F i) : E →ₗ.[ℂ] PiLp 2 F where
  domain := jointOperatorDomain T
  toFun := (WithLp.linearEquiv 2 ℂ (∀ i, F i)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (T i).toFun.comp
      (Submodule.inclusion (iInf_le (fun j => (T j).domain) i)))

@[simp] theorem jointOperator_apply (T : ∀ i, E →ₗ.[ℂ] F i)
    (u : jointOperatorDomain T) (i : ι) :
    jointOperator T u i = T i (Submodule.inclusion
      (iInf_le (fun j => (T j).domain) i) u) := rfl

theorem mem_jointOperator_graph_iff (T : ∀ i, E →ₗ.[ℂ] F i)
    {x : E} {v : PiLp 2 F} :
    (x, v) ∈ (jointOperator T).graph ↔ ∀ i, (x, v i) ∈ (T i).graph := by
  constructor
  · intro h i
    obtain ⟨u, hu, hv⟩ := (jointOperator T).mem_graph_iff.mp h
    refine (T i).mem_graph_iff.mpr ⟨Submodule.inclusion
      (iInf_le (fun j => (T j).domain) i) u, hu, ?_⟩
    exact congrArg (fun w : PiLp 2 F => w i) hv
  · intro h
    have hx : x ∈ jointOperatorDomain T := by
      apply (Submodule.mem_iInf (fun i => (T i).domain)).mpr
      intro i
      obtain ⟨u, hu, _⟩ := (T i).mem_graph_iff.mp (h i)
      change (u : E) = x at hu
      rw [← hu]
      exact u.property
    let u : jointOperatorDomain T := ⟨x, hx⟩
    refine (jointOperator T).mem_graph_iff.mpr ⟨u, rfl, ?_⟩
    apply WithLp.ofLp_injective 2
    funext i
    obtain ⟨w, hw, hwi⟩ := (T i).mem_graph_iff.mp (h i)
    change (w : E) = x at hw
    change T i (Submodule.inclusion (iInf_le (fun j => (T j).domain) i) u) = v i
    have he : Submodule.inclusion (iInf_le (fun j => (T j).domain) i) u = w :=
      Subtype.ext hw.symm
    rw [he]
    exact hwi

theorem jointOperator_closed (T : ∀ i, E →ₗ.[ℂ] F i)
    (hT : ∀ i, (T i).IsClosed) : (jointOperator T).IsClosed := by
  have he : ((jointOperator T).graph : Set (E × PiLp 2 F)) =
      ⋂ i, {p : E × PiLp 2 F | (p.1, p.2 i) ∈ (T i).graph} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_jointOperator_graph_iff T
  change IsClosed ((jointOperator T).graph : Set (E × PiLp 2 F))
  rw [he]
  apply isClosed_iInter
  intro i
  have hci : Continuous (fun v : PiLp 2 F => v i) := PiLp.continuous_apply 2 F i
  exact (hT i).preimage (continuous_fst.prodMk (hci.comp continuous_snd))

theorem jointOperator_graph_complete [CompleteSpace E] [∀ i, CompleteSpace (F i)]
    (T : ∀ i, E →ₗ.[ℂ] F i) (hT : ∀ i, (T i).IsClosed) :
    CompleteSpace (GraphDomain (jointOperator T) (jointOperator_closed T hT)) := inferInstance

theorem jointOperator_graph_norm_sq (T : ∀ i, E →ₗ.[ℂ] F i)
    (hT : ∀ i, (T i).IsClosed)
    (v : GraphDomain (jointOperator T) (jointOperator_closed T hT)) :
    ‖v‖ ^ 2 = ‖graphInclusion (jointOperator T) (jointOperator_closed T hT) v‖ ^ 2 +
      ∑ i, ‖graphAction (jointOperator T) (jointOperator_closed T hT) v i‖ ^ 2 := by
  rw [graphDomain_norm_sq, PiLp.norm_sq_eq_of_L2]

end Spatial.Operators

end
end

section

/-! Weights: actual fiber weights and their bounded reciprocal maps.
The carrier is a named copy of the canonical Spatial Hilbert sum. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace SpatialInteraction
open Spatial

def totalMomentum (n : ℕ) (k : Spatial.Bosons.Coordinates n) : Spatial.EuclideanSpace3 := ∑ i, k i

def freeSymbol (P : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) : ℝ :=
  ‖totalMomentum n k - P‖ ^ 2 + (n : ℝ)

def energyWeight (P : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) : ℝ :=
  Real.sqrt (1 + freeSymbol P n k)

def operatorGraphWeight (P : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) : ℝ :=
  Real.sqrt (1 + freeSymbol P n k ^ 2)

theorem totalMomentum_permutation (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Spatial.Bosons.Coordinates n) : totalMomentum n (fun i => k (τ i)) = totalMomentum n k := by
  exact Equiv.sum_comp τ k

theorem totalMomentum_measurable (n : ℕ) : Measurable (totalMomentum n) := by
  unfold totalMomentum
  fun_prop

theorem freeSymbol_measurable (P : Spatial.EuclideanSpace3) (n : ℕ) : Measurable (freeSymbol P n) :=
  (((totalMomentum_measurable n).sub measurable_const).norm.pow_const 2).add measurable_const

theorem freeSymbol_nonneg (P : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    0 ≤ freeSymbol P n k := by unfold freeSymbol; positivity

theorem energyWeight_measurable (P : Spatial.EuclideanSpace3) (n : ℕ) : Measurable (energyWeight P n) :=
  (measurable_const.add (freeSymbol_measurable P n)).sqrt

theorem operatorGraphWeight_measurable (P : Spatial.EuclideanSpace3) (n : ℕ) :
    Measurable (operatorGraphWeight P n) :=
  (measurable_const.add ((freeSymbol_measurable P n).pow_const 2)).sqrt

theorem energyWeight_ge_one (P : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    1 ≤ energyWeight P n k := by
  apply Real.le_sqrt_of_sq_le
  have h := freeSymbol_nonneg P n k
  linarith

theorem operatorGraphWeight_ge_one (P : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    1 ≤ operatorGraphWeight P n k := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (freeSymbol P n k)]

theorem energyWeight_sq (P : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    energyWeight P n k ^ 2 = 1 + freeSymbol P n k :=
  Real.sq_sqrt (by linarith [freeSymbol_nonneg P n k])

theorem freeSymbol_permutation (P : Spatial.EuclideanSpace3) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Spatial.Bosons.Coordinates n) : freeSymbol P n (fun i => k (τ i)) = freeSymbol P n k := by
  simp only [freeSymbol, totalMomentum_permutation]

theorem energyWeight_permutation (P : Spatial.EuclideanSpace3) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Spatial.Bosons.Coordinates n) : energyWeight P n (fun i => k (τ i)) = energyWeight P n k := by
  simp only [energyWeight, freeSymbol_permutation]

/-- A symmetric weight preserves the actual Spatial symmetric subspace under all bounded
Borel functions of that weight. This instantiates the retained weighted-space API. -/
theorem symmetricWeight_functionalInvariant (n : ℕ) {w : Spatial.Bosons.Coordinates n → ℝ}
    (hw : Measurable w)
    (hp : ∀ (τ : Equiv.Perm (Fin n)) k, w (fun i => k (τ i)) = w k) :
    Spatial.HilbertSpace.FunctionalWeightInvariant (Spatial.Bosons.symmetricSector n) hw := by
  intro a ha c hc u
  apply (Spatial.Bosons.symmetricSector_mem_iff n _).mpr
  intro τ
  have hsymm := (Spatial.Bosons.symmetricSector_mem_iff n _).mp u.property τ
  have hm := Spatial.Analysis.boundedMultiplier_ae (a ∘ w) (ha.comp hw)
    (Eventually.of_forall (fun k => hc (w k))) (u : Spatial.Bosons.AmbientSector n)
  filter_upwards [hm,
    (Spatial.Bosons.coordinatePermutation_preserving n τ).quasiMeasurePreserving.ae hm,
    hsymm] with k hout hin hs
  simp only [Spatial.Bosons.coordinatePermutation_eq] at hin
  change _ = _
  rw [← hin, ← hout]
  simp only [Function.comp_apply]
  rw [hp τ k, hs]

def energyWeightInvariant (P : Spatial.EuclideanSpace3) (n : ℕ) :
    Spatial.HilbertSpace.WeightInvariant (Spatial.Bosons.symmetricSector n)
      (energyWeight_measurable P n) (energyWeight_ge_one P n) :=
  Spatial.HilbertSpace.weightInvariant_of_functional (energyWeight_ge_one P n)
    (symmetricWeight_functionalInvariant n (energyWeight_measurable P n)
      (fun τ k => energyWeight_permutation P n τ k))

/-- Reciprocal weight on each original Spatial sector, with the scalar vacuum explicit. -/
def sectorEnergyEmbedding (P : Spatial.EuclideanSpace3) : ∀ n, Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n
  | 0 => (((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | n + 1 => Spatial.HilbertSpace.restrictedReciprocal (energyWeightInvariant P (n+1))

theorem sectorEnergyEmbedding_norm (P : Spatial.EuclideanSpace3) (n : ℕ) :
    ‖sectorEnergyEmbedding P n‖ ≤ 1 := by
  cases n with
  | zero =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖(((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) • z‖ ≤ 1 * ‖z‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
    apply inv_le_one_of_one_le₀
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ‖P‖]
  | succ n => exact Spatial.HilbertSpace.restrictedWeightEmbedding_norm (energyWeightInvariant P (n+1))

/-- Complete graph coordinates; this is never the ambient-norm domain subtype. -/
def EnergySpace (_P : Spatial.EuclideanSpace3) := Spatial.Bosons.BosonicFockSpace

instance (P : Spatial.EuclideanSpace3) : NormedAddCommGroup (EnergySpace P) :=
  inferInstanceAs (NormedAddCommGroup Spatial.Bosons.BosonicFockSpace)
instance (P : Spatial.EuclideanSpace3) : InnerProductSpace ℂ (EnergySpace P) :=
  inferInstanceAs (InnerProductSpace ℂ Spatial.Bosons.BosonicFockSpace)
instance (P : Spatial.EuclideanSpace3) : CompleteSpace (EnergySpace P) :=
  inferInstanceAs (CompleteSpace Spatial.Bosons.BosonicFockSpace)

def energyCoordinates (P : Spatial.EuclideanSpace3) : EnergySpace P ≃ₗᵢ[ℂ] Spatial.Bosons.BosonicFockSpace :=
  LinearIsometryEquiv.refl ℂ Spatial.Bosons.BosonicFockSpace

def energyEmbedding (P : Spatial.EuclideanSpace3) : EnergySpace P →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (Spatial.HilbertSpace.diagonalMap (sectorEnergyEmbedding P) zero_le_one
    (sectorEnergyEmbedding_norm P)).comp
      (energyCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem energyEmbedding_apply (P : Spatial.EuclideanSpace3) (x : EnergySpace P) (n : ℕ) :
    energyEmbedding P x n = sectorEnergyEmbedding P n (energyCoordinates P x n) := rfl

theorem energyEmbedding_opNorm (P : Spatial.EuclideanSpace3) : ‖energyEmbedding P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖Spatial.HilbertSpace.diagonalMap (sectorEnergyEmbedding P) zero_le_one
    (sectorEnergyEmbedding_norm P) (energyCoordinates P x)‖ ≤ 1 * ‖x‖
  have h := Spatial.HilbertSpace.diagonal_norm_bound (sectorEnergyEmbedding P) zero_le_one
    (sectorEnergyEmbedding_norm P) (energyCoordinates P x)
  change ‖Spatial.HilbertSpace.diagonalLinear (sectorEnergyEmbedding P)
    (sectorEnergyEmbedding_norm P) (energyCoordinates P x)‖ ≤ 1 * ‖x‖
  simpa only [LinearIsometryEquiv.norm_map] using h

theorem vacuumEnergyWeight_ne_zero (P : Spatial.EuclideanSpace3) : Real.sqrt (1 + ‖P‖ ^ 2) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by positivity))

theorem sectorEnergyEmbedding_injective (P : Spatial.EuclideanSpace3) (n : ℕ) :
    Function.Injective (sectorEnergyEmbedding P n) := by
  cases n with
  | zero =>
    change Function.Injective (fun z : ℂ =>
      (((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) * z)
    intro x y h
    exact mul_left_cancel₀ (by exact_mod_cast inv_ne_zero (vacuumEnergyWeight_ne_zero P)) h
  | succ n => exact Spatial.HilbertSpace.restrictedWeightEmbedding_injective (energyWeightInvariant P (n+1))

theorem energyEmbedding_injective (P : Spatial.EuclideanSpace3) : Function.Injective (energyEmbedding P) := by
  intro x y h
  apply (energyCoordinates P).injective
  apply lp.ext
  funext n
  apply sectorEnergyEmbedding_injective P n
  exact congrArg (fun u : Spatial.Bosons.BosonicFockSpace => u n) h

/-- Maximal sector multiplication by the actual energy weight. -/
def sectorEnergyWeightOperator (P : Spatial.EuclideanSpace3) :
    ∀ n, Spatial.Bosons.Sector n →ₗ.[ℂ] Spatial.Bosons.Sector n
  | 0 => (((Real.sqrt (1 + ‖P‖ ^ 2) : ℝ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toPMap ⊤
  | n+1 =>
    { domain := Spatial.HilbertSpace.restrictedWeightDomain (Spatial.Bosons.symmetricSector (n+1))
        (energyWeight P (n+1))
      toFun := Spatial.HilbertSpace.restrictedWeightProduct (energyWeightInvariant P (n+1)) }

def sectorEnergyEmbeddingInput (P : Spatial.EuclideanSpace3) (n : ℕ) (x : Spatial.Bosons.Sector n) :
    (sectorEnergyWeightOperator P n).domain := by
  cases n with
  | zero =>
    change ℂ at x
    change (⊤ : Submodule ℂ ℂ)
    exact ⟨sectorEnergyEmbedding P 0 x, Submodule.mem_top⟩
  | succ n => exact ⟨sectorEnergyEmbedding P (n+1) x,
      Spatial.HilbertSpace.restrictedWeightEmbedding_mem (energyWeightInvariant P (n+1)) x⟩

theorem sectorEnergyEmbeddingInput_coe (P : Spatial.EuclideanSpace3) (n : ℕ) (x : Spatial.Bosons.Sector n) :
    (sectorEnergyEmbeddingInput P n x : Spatial.Bosons.Sector n) = sectorEnergyEmbedding P n x := by
  cases n <;> rfl

theorem sectorEnergyWeight_embedding (P : Spatial.EuclideanSpace3) (n : ℕ) (x : Spatial.Bosons.Sector n) :
    sectorEnergyWeightOperator P n (sectorEnergyEmbeddingInput P n x) = x := by
  cases n with
  | zero =>
    change ℂ at x
    change (Real.sqrt (1 + ‖P‖ ^ 2) : ℂ) *
      ((((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) * x) = x
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (vacuumEnergyWeight_ne_zero P)]
    simp
  | succ n => exact Spatial.HilbertSpace.restricted_product_embedding (energyWeightInvariant P (n+1)) x

theorem sectorEnergyEmbedding_weight (P : Spatial.EuclideanSpace3) (n : ℕ)
    (u : (sectorEnergyWeightOperator P n).domain) :
    sectorEnergyEmbedding P n (sectorEnergyWeightOperator P n u) = (u : Spatial.Bosons.Sector n) := by
  cases n with
  | zero =>
    let z : ℂ := (u : Spatial.Bosons.Sector 0)
    change (((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (1 + ‖P‖ ^ 2) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (vacuumEnergyWeight_ne_zero P)]
    simp
  | succ n => exact Spatial.HilbertSpace.restricted_embedding_product (energyWeightInvariant P (n+1)) u

/-- The joint maximal weighted domain requires a square-summable weighted output. -/
def energyWeightOperator (P : Spatial.EuclideanSpace3) : Spatial.Bosons.BosonicFockSpace →ₗ.[ℂ] Spatial.Bosons.BosonicFockSpace :=
  Spatial.Bosons.operatorSum Spatial.Bosons.Sector (sectorEnergyWeightOperator P)

theorem energyEmbedding_mem_domain (P : Spatial.EuclideanSpace3) (x : EnergySpace P) :
    energyEmbedding P x ∈ (energyWeightOperator P).domain := by
  apply (energyWeightOperator P).mem_domain_of_mem_graph (y := energyCoordinates P x)
  change (energyEmbedding P x, energyCoordinates P x) ∈
    (Spatial.Bosons.operatorSum Spatial.Bosons.Sector (sectorEnergyWeightOperator P)).graph
  rw [Spatial.Bosons.operatorSum_graph_iff]
  intro n
  have h := (sectorEnergyWeightOperator P n).mem_graph
    (sectorEnergyEmbeddingInput P n (energyCoordinates P x n))
  rw [sectorEnergyWeight_embedding] at h
  simpa only [sectorEnergyEmbeddingInput_coe, energyEmbedding_apply] using h

theorem energyEmbedding_range (P : Spatial.EuclideanSpace3) : Set.range (energyEmbedding P) =
    ((energyWeightOperator P).domain : Set Spatial.Bosons.BosonicFockSpace) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    exact energyEmbedding_mem_domain P x
  · intro hu
    let z := (energyWeightOperator P) ⟨u, hu⟩
    refine ⟨(energyCoordinates P).symm z, ?_⟩
    apply lp.ext
    funext n
    change sectorEnergyEmbedding P n (energyCoordinates P ((energyCoordinates P).symm z) n) = u n
    rw [LinearIsometryEquiv.apply_symm_apply]
    have he := Spatial.Bosons.operatorSum_apply_component Spatial.Bosons.Sector
      (sectorEnergyWeightOperator P) ⟨u, hu⟩ n
    change sectorEnergyWeightOperator P n
      (Spatial.Bosons.operatorSumInput Spatial.Bosons.Sector (sectorEnergyWeightOperator P) ⟨u,hu⟩ n) = z n at he
    rw [← he]
    exact sectorEnergyEmbedding_weight P n _

theorem sectorEnergyWeight_domain_dense (P : Spatial.EuclideanSpace3) (n : ℕ) :
    Dense ((sectorEnergyWeightOperator P n).domain : Set (Spatial.Bosons.Sector n)) := by
  cases n with
  | zero =>
    change Dense ((⊤ : Submodule ℂ ℂ) : Set ℂ)
    simp
  | succ n =>
    have h := Spatial.HilbertSpace.restrictedWeightEmbedding_dense (energyWeightInvariant P (n+1))
    change Dense (Set.range (Spatial.HilbertSpace.restrictedWeightEmbedding
      (energyWeightInvariant P (n+1)))) at h
    rw [Spatial.HilbertSpace.restrictedWeightEmbedding_range] at h
    exact h

theorem energyEmbedding_dense (P : Spatial.EuclideanSpace3) : DenseRange (energyEmbedding P) := by
  change Dense (Set.range (energyEmbedding P))
  rw [energyEmbedding_range]
  exact Spatial.Bosons.operatorSum_dense Spatial.Bosons.Sector (sectorEnergyWeightOperator P)
    (sectorEnergyWeight_domain_dense P)

/-- ElectronPhononSpace representatives always use the existing vacuum/positive-sector maps. -/
def physicalSector : ∀ n, Spatial.Bosons.Sector n →ₗᵢ[ℂ] Spatial.Bosons.AmbientSector n
  | 0 => Spatial.Bosons.vacuumAdapter.toLinearIsometry
  | n+1 => Spatial.Bosons.sectorInclusion n

theorem energyWeight_zero (P : Spatial.EuclideanSpace3) (k : Spatial.Bosons.Coordinates 0) :
    energyWeight P 0 k = Real.sqrt (1 + ‖P‖ ^ 2) := by
  simp [energyWeight, freeSymbol, totalMomentum]

/-- Exact recovery of the weighted physical representative, including the scalar vacuum. -/
theorem energyEmbedding_weighted_ae (P : Spatial.EuclideanSpace3) (x : EnergySpace P) (n : ℕ) :
    (fun k => (energyWeight P n k : ℂ) • physicalSector n (energyEmbedding P x n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
      physicalSector n (energyCoordinates P x n) := by
  cases n with
  | zero =>
    filter_upwards [Spatial.Bosons.vacuumAdapter_ae (energyEmbedding P x 0),
      Spatial.Bosons.vacuumAdapter_ae (energyCoordinates P x 0)] with k hu hv
    change (energyWeight P 0 k : ℂ) *
      Spatial.Bosons.vacuumAdapterIsometry (energyEmbedding P x 0) k =
      Spatial.Bosons.vacuumAdapterIsometry (energyCoordinates P x 0) k
    rw [hu, hv, energyWeight_zero]
    let z : ℂ := energyCoordinates P x 0
    change (Real.sqrt (1 + ‖P‖ ^ 2) : ℂ) *
      ((((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (vacuumEnergyWeight_ne_zero P)]
    simp
  | succ n =>
    exact Spatial.HilbertSpace.reciprocalMap_weighted_ae (energyWeight_measurable P (n+1))
      (energyWeight_ge_one P (n+1)) (physicalSector (n+1) (energyCoordinates P x (n+1)))

/-- The literal free fiber expectation on each physical sector. -/
def freeSectorEnergy (P : Spatial.EuclideanSpace3) (n : ℕ) (u : Spatial.Bosons.Sector n) : ℝ :=
  ∫ k, freeSymbol P n k * ‖physicalSector n u k‖ ^ 2 ∂Spatial.Bosons.sectorMeasure n

def freeEnergy (P : Spatial.EuclideanSpace3) (u : Spatial.Bosons.BosonicFockSpace) : ℝ :=
  ∑' n, freeSectorEnergy P n (u n)

theorem freeSectorEnergy_integrable (P : Spatial.EuclideanSpace3) (x : EnergySpace P) (n : ℕ) :
    Integrable (fun k => freeSymbol P n k *
      ‖physicalSector n (energyEmbedding P x n) k‖ ^ 2) (Spatial.Bosons.sectorMeasure n) := by
  have hv := (Lp.memLp (physicalSector n (energyCoordinates P x n))).integrable_norm_pow
    (p := 2) (by norm_num)
  have hu := (Lp.memLp (physicalSector n (energyEmbedding P x n))).integrable_norm_pow
    (p := 2) (by norm_num)
  apply (hv.sub hu).congr
  filter_upwards [energyEmbedding_weighted_ae P x n] with k hk
  simp only [Pi.sub_apply]
  rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    energyWeight_sq]
  ring

theorem freeSectorEnergy_embedding (P : Spatial.EuclideanSpace3) (x : EnergySpace P) (n : ℕ) :
    freeSectorEnergy P n (energyEmbedding P x n) =
      ‖energyCoordinates P x n‖ ^ 2 - ‖energyEmbedding P x n‖ ^ 2 := by
  let v := physicalSector n (energyCoordinates P x n)
  let u := physicalSector n (energyEmbedding P x n)
  have hv := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have hu := (Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)
  have he : (fun k => ‖v k‖ ^ 2 - ‖u k‖ ^ 2) =ᵐ[Spatial.Bosons.sectorMeasure n]
      (fun k => freeSymbol P n k * ‖u k‖ ^ 2) := by
    filter_upwards [energyEmbedding_weighted_ae P x n] with k hk
    change (energyWeight P n k : ℂ) • u k = v k at hk
    rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      energyWeight_sq]
    ring
  have h := integral_congr_ae he
  rw [integral_sub hv hu, ← Spatial.Analysis.l2_norm_sq (𝕜 := ℂ),
    ← Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)] at h
  change ‖physicalSector n (energyCoordinates P x n)‖ ^ 2 -
    ‖physicalSector n (energyEmbedding P x n)‖ ^ 2 = freeSectorEnergy P n (energyEmbedding P x n) at h
  simpa only [LinearIsometry.norm_map] using h.symm

theorem freeSectorEnergy_summable (P : Spatial.EuclideanSpace3) (x : EnergySpace P) :
    Summable (fun n => freeSectorEnergy P n (energyEmbedding P x n)) := by
  simp_rw [freeSectorEnergy_embedding]
  exact ((Spatial.Analysis.memℓp_two_iff_sq _).mp (energyCoordinates P x).property).sub
    ((Spatial.Analysis.memℓp_two_iff_sq _).mp (energyEmbedding P x).property)

theorem energyEmbedding_norm_identity (P : Spatial.EuclideanSpace3) (x : EnergySpace P) :
    ‖x‖ ^ 2 = ‖energyEmbedding P x‖ ^ 2 + freeEnergy P (energyEmbedding P x) := by
  have hx := (Spatial.Analysis.memℓp_two_iff_sq _).mp (energyCoordinates P x).property
  have hu := (Spatial.Analysis.memℓp_two_iff_sq _).mp (energyEmbedding P x).property
  have he : freeEnergy P (energyEmbedding P x) =
      ‖energyCoordinates P x‖ ^ 2 - ‖energyEmbedding P x‖ ^ 2 := by
    unfold freeEnergy
    simp_rw [freeSectorEnergy_embedding]
    rw [Summable.tsum_sub hx hu, ← Spatial.Bosons.carrier_norm_sq, ← Spatial.Bosons.carrier_norm_sq]
  rw [he, LinearIsometryEquiv.norm_map]
  ring

end SpatialInteraction

end
end
