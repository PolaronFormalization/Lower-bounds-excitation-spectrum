import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Probability.EmpiricalDensityKernels
import StrongCoupling.Spatial.Probability.EmpiricalDistanceContinuity
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction

/-!
# Empirical Center Score Map
-/

section

noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem empiricalConfigurationMeasure_eq_mass_smul_normalized {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ≥0) (Y : Coordinates n) :
    empiricalConfigurationMeasure c Y = ((n:ℝ≥0)*c) • normalizedEmpiricalMeasure Y := by
  have hn0 : (n:ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [normalizedEmpiricalMeasure,empiricalConfigurationMeasure,smul_smul]
  congr 1
  rw [mul_comm (n:ℝ≥0) c,mul_assoc,mul_inv_cancel₀ hn0,mul_one]

theorem empiricalConfigurationMeasure_zero (c : ℝ≥0) (Y : Coordinates 0) :
    empiricalConfigurationMeasure c Y = 0 := by simp [empiricalConfigurationMeasure]

theorem weightedEmpiricalOrbitDistance_lipschitz {n : ℕ} (hn : 1 ≤ n)
    (ref : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ref] (c : ℝ≥0) :
    LipschitzWith ((n:ℝ≥0)*c) (fun Y : Coordinates n =>
      boundedLipschitzOrbitDistance ref (empiricalConfigurationMeasure c Y)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hβ : boundedLipschitzDistance (empiricalConfigurationMeasure c x) (empiricalConfigurationMeasure c y) ≤
      (((n:ℝ≥0)*c:ℝ≥0):ℝ)*dist x y := by
    rw [empiricalConfigurationMeasure_eq_mass_smul_normalized hn c x,
      empiricalConfigurationMeasure_eq_mass_smul_normalized hn c y,boundedLipschitzDistance_smul]
    exact mul_le_mul_of_nonneg_left ((boundedLipschitzDistance_empirical_bound hn x y).trans
      (empirical_average_coordinate_bound hn x y)) (NNReal.coe_nonneg _)
  have he := (boundedLipschitzOrbitDistance_lipschitz_finite ref (empiricalConfigurationMeasure c x)
    (empiricalConfigurationMeasure c y)).trans hβ
  simpa only [Real.dist_eq] using he

theorem weightedEmpiricalOrbitDistance_continuous (n : ℕ)
    (ref : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ref] (c : ℝ≥0) :
    Continuous (fun Y : Coordinates n => boundedLipschitzOrbitDistance ref (empiricalConfigurationMeasure c Y)) := by
  cases n with
  | zero =>
    have he : (fun Y : Coordinates 0 => boundedLipschitzOrbitDistance ref (empiricalConfigurationMeasure c Y)) =
        (fun _ : Coordinates 0 => boundedLipschitzOrbitDistance ref 0) :=
      funext (fun Y => by rw [empiricalConfigurationMeasure_zero])
    rw [he]
    exact continuous_const
  | succ n => exact (weightedEmpiricalOrbitDistance_lipschitz (by omega) ref c).continuous

def empiricalOrbitDistance (α : ℝ) (ref : Measure Spatial.EuclideanSpace3)
    (c : JointConfiguration) : ℝ :=
  boundedLipschitzOrbitDistance ref (scaledEmpiricalConfigurationMeasure α c.2)

theorem empiricalOrbitDistance_measurable (α : ℝ)
    (ref : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ref] :
    Measurable (empiricalOrbitDistance α ref) := by
  apply jointConfiguration_measurable
  intro n
  exact (weightedEmpiricalOrbitDistance_continuous n ref (Real.toNNReal ((α^2)⁻¹))).measurable

def empiricalMass (α : ℝ) (c : JointConfiguration) : ℝ := (c.1:ℝ)*(α^2)⁻¹

theorem empiricalMass_measurable (α : ℝ) : Measurable (empiricalMass α) := by
  apply jointConfiguration_measurable
  intro n
  change Measurable (fun _Y : Coordinates n => (n:ℝ)*(α^2)⁻¹)
  exact measurable_const

theorem empiricalMass_nonneg (α : ℝ) (c : JointConfiguration) : 0 ≤ empiricalMass α c := by
  unfold empiricalMass
  positivity

theorem empiricalMass_cutoff_bound (u : ElectronPhononSpace) (N : ℕ)
    (hu : (cutoff Sector N).compLp u = u) (α C₀ : ℝ) (hα : 0 < α) (hN : (N:ℝ) ≤ C₀*α^2) :
    ∀ᵐ c ∂jointConfigurationMeasure u, empiricalMass α c ≤ C₀ := by
  filter_upwards [jointConfigurationMeasure_ae_cutoff u N hu] with c hc
  have hn : (c.1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hc
  change (c.1:ℝ)*(α^2)⁻¹ ≤ C₀
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (sq_pos_of_pos hα)).mpr (hn.trans hN)

theorem scaledEmpiricalConfigurationMeasure_mass {n : ℕ} (α : ℝ) (Y : Coordinates n) :
    (scaledEmpiricalConfigurationMeasure α Y).real univ = (n:ℝ)*(α^2)⁻¹ := by
  cases n with
  | zero => simp [scaledEmpiricalConfigurationMeasure,empiricalConfigurationMeasure]
  | succ n =>
    have hn : 1 ≤ n+1 := by omega
    let := normalizedEmpiricalMeasure_isProbability hn Y
    rw [scaledEmpiricalConfigurationMeasure,empiricalConfigurationMeasure_eq_mass_smul_normalized hn,
      measureReal_nnreal_smul_apply,probReal_univ,mul_one]
    simp only [NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α))]

/-- Literal constant kernels give POWERS OF THE actual MASS, including all
repeated indices. This is not the normal-ordered falling factorial. -/
theorem densityPolynomialObservable_empirical_one {k n : ℕ} (α : ℝ) (Y : Coordinates n) :
    densityPolynomialObservable (fun _ : Coordinates k => (1:ℝ)) (scaledEmpiricalConfigurationMeasure α Y) =
      ((n:ℝ)*(α^2)⁻¹)^k := by
  rw [densityPolynomialObservable_empirical_eq_sum]
  simp only [empiricalTupleSum,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_pow,mul_pow]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem weightedEmpirical_BL_pair_bound {n : ℕ} (c : ℝ≥0) (x y : Coordinates n) :
    boundedLipschitzDistance (empiricalConfigurationMeasure c x) (empiricalConfigurationMeasure c y) ≤
      (((n:ℝ≥0)*c:ℝ≥0):ℝ)*dist x y := by
  cases n with
  | zero => simp only [empiricalConfigurationMeasure_zero,boundedLipschitzDistance_self,
      Nat.cast_zero,zero_mul,NNReal.coe_zero,le_refl]
  | succ n =>
    have hn : 1 ≤ n+1 := by omega
    rw [empiricalConfigurationMeasure_eq_mass_smul_normalized hn c x,
      empiricalConfigurationMeasure_eq_mass_smul_normalized hn c y,boundedLipschitzDistance_smul]
    exact mul_le_mul_of_nonneg_left ((boundedLipschitzDistance_empirical_bound hn x y).trans
      (empirical_average_coordinate_bound hn x y)) (NNReal.coe_nonneg _)

theorem weightedEmpiricalReferenceDistance_lipschitz (n : ℕ)
    (ref : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ref] (c : ℝ≥0) :
    LipschitzWith ((n:ℝ≥0)*c) (fun Y : Coordinates n =>
      boundedLipschitzDistance (empiricalConfigurationMeasure c Y) ref) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (boundedLipschitzDistance_reverse_triangle_finite (empiricalConfigurationMeasure c x)
    (empiricalConfigurationMeasure c y) ref).trans (weightedEmpirical_BL_pair_bound c x y)
  simpa only [Real.dist_eq] using h

end Spatial.Analysis

end
end

section

/-!
# Measurable least-index partitions and pointwise limits

The partition and selector work for arbitrary measurable targets. The limit
statements apply, in particular, to finite-dimensional real Hilbert spaces
with their Borel measurable structures.
-/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X Y : Type*}

/-- The points whose first membership in a sequence of sets occurs at `n`. -/
def leastIndexCell (A : ℕ → Set X) (n : ℕ) : Set X :=
  A n \ ⋃ k < n, A k

/-- The remaining cell consists of points belonging to none of the sets. -/
def noIndexCell (A : ℕ → Set X) : Set X := (⋃ n, A n)ᶜ

theorem mem_leastIndexCell_iff {A : ℕ → Set X} {n : ℕ} {x : X} :
    x ∈ leastIndexCell A n ↔ x ∈ A n ∧ ∀ k < n, x ∉ A k := by
  simp [leastIndexCell]

theorem mem_noIndexCell_iff {A : ℕ → Set X} {x : X} :
    x ∈ noIndexCell A ↔ ∀ n, x ∉ A n := by
  simp [noIndexCell]

theorem pairwiseDisjoint_leastIndexCell (A : ℕ → Set X) :
    Pairwise (fun m n => Disjoint (leastIndexCell A m) (leastIndexCell A n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hm, hm'⟩ := mem_leastIndexCell_iff.mp hx
  obtain ⟨hn, hn'⟩ := mem_leastIndexCell_iff.mp hy
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hn' m h hm
  · exact hm' n h hn

theorem disjoint_leastIndexCell_noIndexCell (A : ℕ → Set X) (n : ℕ) :
    Disjoint (leastIndexCell A n) (noIndexCell A) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact mem_noIndexCell_iff.mp hy n (mem_leastIndexCell_iff.mp hx).1

theorem iUnion_leastIndexCell (A : ℕ → Set X) :
    (⋃ n, leastIndexCell A n) = ⋃ n, A n := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, (mem_leastIndexCell_iff.mp hn).1⟩
  · intro hx
    have h : ∃ n, x ∈ A n := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨Nat.find h,
      mem_leastIndexCell_iff.mpr ⟨Nat.find_spec h, fun k hk => Nat.find_min h hk⟩⟩

theorem leastIndexCell_cover (A : ℕ → Set X) :
    (⋃ n, leastIndexCell A n) ∪ noIndexCell A = Set.univ := by
  rw [iUnion_leastIndexCell, noIndexCell, Set.union_compl_self]

variable [MeasurableSpace X]

theorem measurableSet_leastIndexCell {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) (n : ℕ) : MeasurableSet (leastIndexCell A n) :=
  (hA n).diff (.iUnion fun k => .iUnion fun _ => hA k)

theorem measurableSet_noIndexCell {A : ℕ → Set X}
    (hA : ∀ n, MeasurableSet (A n)) : MeasurableSet (noIndexCell A) :=
  (MeasurableSet.iUnion hA).compl

/-- Measurability of a function specified on the least-index partition,
including its default value on the remaining cell. -/
theorem measurable_of_leastIndexCells [MeasurableSpace Y]
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    {f : ℕ → X → Y} (hf : ∀ n, Measurable (f n)) {c : Y} {g : X → Y}
    (hcell : ∀ n x, x ∈ leastIndexCell A n → g x = f n x)
    (hdefault : ∀ x, x ∈ noIndexCell A → g x = c) : Measurable g := by
  classical
  intro s hs
  have heq : g ⁻¹' s =
      (noIndexCell A ∩ (fun _ : X => c) ⁻¹' s) ∪
        ⋃ n, leastIndexCell A n ∩ (f n) ⁻¹' s := by
    ext x
    constructor
    · intro hx
      by_cases h : ∃ n, x ∈ leastIndexCell A n
      · obtain ⟨n, hn⟩ := h
        exact Or.inr (Set.mem_iUnion.mpr ⟨n, hn, by simpa [← hcell n x hn] using hx⟩)
      · have hn : x ∈ noIndexCell A := by
          have hcover : x ∈ (⋃ n, leastIndexCell A n) ∪ noIndexCell A := by
            rw [leastIndexCell_cover]
            exact Set.mem_univ x
          exact hcover.resolve_left (by simpa only [Set.mem_iUnion] using h)
        exact Or.inl ⟨hn, by simpa [← hdefault x hn] using hx⟩
    · intro hx
      rcases hx with ⟨hn, hc⟩ | hx
      · simpa [hdefault x hn] using hc
      · obtain ⟨n, hn, hf'⟩ := Set.mem_iUnion.mp hx
        simpa [hcell n x hn] using hf'
  rw [heq]
  exact ((measurableSet_noIndexCell hA).inter (measurable_const hs)).union
    (.iUnion fun n => (measurableSet_leastIndexCell hA n).inter (hf n hs))

/-- Select the map indexed by the least membership index, or the default
value at points that lie outside every set. -/
noncomputable def leastIndexSelection (A : ℕ → Set X) (f : ℕ → X → Y) (c : Y)
    (x : X) : Y := by
  classical
  exact if h : ∃ n, x ∈ A n then f (Nat.find h) x else c

theorem leastIndexSelection_eq_of_mem {A : ℕ → Set X} {f : ℕ → X → Y} {c : Y}
    {n : ℕ} {x : X} (hx : x ∈ leastIndexCell A n) :
    leastIndexSelection A f c x = f n x := by
  classical
  obtain ⟨hn, hmin⟩ := mem_leastIndexCell_iff.mp hx
  have h : ∃ n, x ∈ A n := ⟨n, hn⟩
  have heq : Nat.find h = n := (Nat.find_eq_iff h).mpr ⟨hn, hmin⟩
  simp [leastIndexSelection, h, heq]

theorem leastIndexSelection_eq_default {A : ℕ → Set X} {f : ℕ → X → Y} {c : Y}
    {x : X} (hx : x ∈ noIndexCell A) : leastIndexSelection A f c x = c := by
  classical
  have h : ¬ ∃ n, x ∈ A n := by
    simpa only [not_exists] using mem_noIndexCell_iff.mp hx
  simp [leastIndexSelection, h]

theorem measurable_leastIndexSelection [MeasurableSpace Y]
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    {f : ℕ → X → Y} (hf : ∀ n, Measurable (f n)) (c : Y) :
    Measurable (leastIndexSelection A f c) :=
  measurable_of_leastIndexCells hA hf
    (fun _ _ hx => leastIndexSelection_eq_of_mem hx)
    (fun _ hx => leastIndexSelection_eq_default hx)

/-- Pointwise limits of measurable maps into a metrizable Borel space are
measurable. In particular this applies to finite-dimensional real Hilbert spaces. -/
theorem measurable_of_pointwise_tendsto [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : ℕ → X → Y} {g : X → Y}
    (hf : ∀ n, Measurable (f n))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : Measurable g :=
  measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)

/-- A pointwise Cauchy sequence of measurable maps to a complete metric
Borel space has a measurable pointwise limit. -/
theorem exists_measurable_limit_of_pointwise_cauchy [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : ℕ → X → Y}
    (hf : ∀ n, Measurable (f n)) (hc : ∀ x, CauchySeq (fun n => f n x)) :
    ∃ g : X → Y, Measurable g ∧ ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  classical
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hc x)
  exact ⟨g, measurable_of_pointwise_tendsto hf hg, hg⟩

end MeasureTheory

end

section

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

def empiricalCenterTube (n : ℕ) (c : ℝ≥0) (δ : ℝ) : Set (Coordinates n) :=
  {Y | boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    (empiricalConfigurationMeasure c Y) < δ}

def empiricalCenterReferenceSet (n : ℕ) (c : ℝ≥0) (δ : ℝ) (j : ℕ) : Set (Coordinates n) :=
  empiricalCenterTube n c δ ∩ {Y | boundedLipschitzDistance (empiricalConfigurationMeasure c Y)
    (translatedProbabilityMeasure (rationalCenterPoint j) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ}

def empiricalCenterInitial (n : ℕ) (c : ℝ≥0) (δ : ℝ) : Coordinates n → Spatial.EuclideanSpace3 :=
  leastIndexSelection (empiricalCenterReferenceSet n c δ) (fun j _ => rationalCenterPoint j) 0

theorem isOpen_empiricalCenterTube (n : ℕ) (c : ℝ≥0) (δ : ℝ) :
    IsOpen (empiricalCenterTube n c δ) :=
  isOpen_lt (weightedEmpiricalOrbitDistance_continuous n (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c) continuous_const

theorem measurableSet_empiricalCenterReferenceSet (n : ℕ) (c : ℝ≥0) (δ : ℝ) (j : ℕ) :
    MeasurableSet (empiricalCenterReferenceSet n c δ j) := by
  exact (isOpen_empiricalCenterTube n c δ).measurableSet.inter
    (isOpen_lt (weightedEmpiricalReferenceDistance_lipschitz n
      (translatedProbabilityMeasure (rationalCenterPoint j) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) c).continuous
      continuous_const).measurableSet

theorem measurable_empiricalCenterInitial (n : ℕ) (c : ℝ≥0) (δ : ℝ) :
    Measurable (empiricalCenterInitial n c δ) :=
  measurable_leastIndexSelection (measurableSet_empiricalCenterReferenceSet n c δ)
    (fun _ => measurable_const) 0

theorem empiricalCenterInitial_near {n : ℕ} (c : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (Y : Coordinates n) (hY : Y ∈ empiricalCenterTube n c δ) :
    boundedLipschitzDistance (empiricalConfigurationMeasure c Y)
      (translatedProbabilityMeasure (empiricalCenterInitial n c δ Y) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ := by
  classical
  obtain ⟨j,hj⟩ := exists_rational_center_reference (empiricalConfigurationMeasure c Y) δ hδ hY
  have hex : ∃ j, Y ∈ empiricalCenterReferenceSet n c δ j := ⟨j,hY,hj⟩
  have hmem := (Nat.find_spec hex).2
  simpa only [empiricalCenterInitial,leastIndexSelection,dite_eq_left hex,Set.mem_ofPred_eq] using hmem

theorem empiricalCenterInitial_outside {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (hY : Y ∉ empiricalCenterTube n c δ) :
    empiricalCenterInitial n c δ Y=0 := by
  apply leastIndexSelection_eq_default
  apply mem_noIndexCell_iff.mpr
  intro j hj
  exact hY hj.1

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace Spatial.Analysis

theorem centerScoreMap_empirical {n : ℕ} (c : ℝ≥0)
    (Y : Fin n → Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) :
    centerScoreMap (empiricalConfigurationMeasure c Y) q =
      (c:ℝ) • ∑ i, pekarTranslationScoreVector (Y i-q) := by
  unfold centerScoreMap empiricalConfigurationMeasure
  rw [integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac]
  rfl

theorem measurable_empiricalCenterScoreMap {n : ℕ} (c : ℝ≥0)
    (b : (Fin n → Spatial.EuclideanSpace3) → Spatial.EuclideanSpace3) (hb : Measurable b) :
    Measurable (fun Y => centerScoreMap (empiricalConfigurationMeasure c Y) (b Y)) := by
  simp_rw [centerScoreMap_empirical]
  have hs : Measurable (fun Y => ∑ i : Fin n, pekarTranslationScoreVector (Y i-b Y)) := by
    apply Finset.measurable_sum
    intro i _
    exact pekarTranslationScoreVector_contDiff.continuous.measurable.comp ((measurable_pi_apply i).sub hb)
  convert hs.const_smul (c:ℝ) using 1

end Spatial.Analysis

end
end
