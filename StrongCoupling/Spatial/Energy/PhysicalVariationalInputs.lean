import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.EnergyWindowBounds
import StrongCoupling.Spatial.Energy.UltravioletCutoffNorms
import StrongCoupling.Spatial.Occupation.OccupationBasis
import StrongCoupling.Spatial.Operators.Polarization

/-!
# Physical Variational Inputs
-/

section

/-!
# Finite real variational values of algebraic forms

The norm on the
form domain is its ambient Hilbert norm; no continuity of the form on the
whole domain is assumed. Its restriction to a finite-dimensional trial
subspace is proved continuous.
-/

open Set Metric
open scoped Topology

namespace SpatialVariational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real diagonal of an algebraic sesquilinear form. For a Hermitian
form its complex diagonal is real, so this is its quadratic energy. -/
def energy (q : Spatial.Operators.AlgebraicForm E) (u : E) : ℝ := (q u u).re

theorem hermitian_diagonal_eq_ofReal_energy (q : Spatial.Operators.AlgebraicForm E)
    (hq : ∀ u v, q u v = star (q v u)) (u : E) :
    q u u = (energy q u : ℂ) := by
  apply Complex.ext
  · rfl
  · change (q u u).im = 0
    have h := congrArg Complex.im (hq u u)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith

/-- Unit-vector energies in a trial subspace. -/
def unitEnergySet (q : Spatial.Operators.AlgebraicForm E) (V : Submodule ℂ E) : Set ℝ :=
  (fun u : V => energy q (u : E)) '' sphere (0 : V) 1

/-- The Rayleigh supremum of a trial subspace. The extrema lemmas below
establish nonemptiness and boundedness before using its order properties. -/
noncomputable def rayleighSup (q : Spatial.Operators.AlgebraicForm E)
    (V : Submodule ℂ E) : ℝ := sSup (unitEnergySet q V)

/-- The finite-dimensional trial subspaces of dimension `n`. -/
def trialSubspaces (n : ℕ) : Set (Submodule ℂ E) :=
  {V | FiniteDimensional ℂ V ∧ Module.finrank ℂ V = n}

/-- The real min-max value, with the first index equal to one. -/
noncomputable def minmaxValue (q : Spatial.Operators.AlgebraicForm E) (n : ℕ) : ℝ :=
  sInf (rayleighSup q '' trialSubspaces (E := E) n)

/-- Finite-dimensional restrictions of an algebraic sesquilinear diagonal
are continuous, even when the form on the ambient domain is unbounded. -/
theorem continuous_energy_restrict (q : Spatial.Operators.AlgebraicForm E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] :
    Continuous (fun u : V => energy q (u : E)) := by
  classical
  let b := Module.finBasis ℂ V
  have hcoord (i : Fin (Module.finrank ℂ V)) :
      Continuous (fun u : V => b.repr u i) :=
    (b.coord i).continuous_of_finiteDimensional
  have hexp (u : V) : q (u : E) (u : E) =
      ∑ i, (starRingEnd ℂ) (b.repr u i) *
        (∑ j, b.repr u j * q (b i : E) (b j : E)) := by
    have hu : (∑ i, b.repr u i • (b i : E)) = (u : E) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg V.subtype (b.sum_repr u)
    rw [← hu]
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpoly : Continuous (fun u : V =>
      ∑ i, (starRingEnd ℂ) (b.repr u i) *
        (∑ j, b.repr u j * q (b i : E) (b j : E))) := by
    apply continuous_finsetSum
    intro i _
    apply Continuous.mul
    · exact continuous_star.comp (hcoord i)
    · exact continuous_finsetSum _ (fun j _ => (hcoord j).mul continuous_const)
  have hdiag : Continuous (fun u : V => q (u : E) (u : E)) := by
    have heq := funext hexp
    rw [heq]
    exact hpoly
  exact Complex.continuous_re.comp hdiag

theorem unitEnergySet_bddAbove (q : Spatial.Operators.AlgebraicForm E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] : BddAbove (unitEnergySet q V) :=
  (isCompact_sphere (0 : V) 1).bddAbove_image (continuous_energy_restrict q V).continuousOn

theorem unitEnergySet_nonempty (q : Spatial.Operators.AlgebraicForm E)
    (V : Submodule ℂ E) [Nontrivial V] : (unitEnergySet q V).Nonempty :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).image _

theorem energy_le_rayleighSup (q : Spatial.Operators.AlgebraicForm E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {u : V} (hu : ‖u‖ = 1) :
    energy q (u : E) ≤ rayleighSup q V := by
  apply le_csSup (unitEnergySet_bddAbove q V)
  exact ⟨u, by simpa only [mem_sphere_iff_norm, sub_zero] using hu, rfl⟩

/-- A lower form bound gives the same lower bound for each nontrivial
finite-dimensional trial supremum. -/
theorem le_rayleighSup_of_lower_bound (q : Spatial.Operators.AlgebraicForm E)
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ energy q u)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] [Nontrivial V] :
    b ≤ rayleighSup q V := by
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : V))).mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have hu' : ‖u‖ = 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using hu
  have h := hb (u : E)
  have hnorm : ‖(u : E)‖ = 1 := hu'
  rw [hnorm, one_pow, mul_one] at h
  exact h.trans (energy_le_rayleighSup q V hu')

/-- Independent vectors supply an admissible trial space; no spectral
information is required. -/
theorem trialSubspaces_nonempty_of_linearIndependent {n : ℕ} {u : Fin n → E}
    (hu : LinearIndependent ℂ u) : (trialSubspaces (E := E) n).Nonempty := by
  refine ⟨Submodule.span ℂ (Set.range u), ?_, ?_⟩
  · exact Module.Finite.span_of_finite ℂ (Set.finite_range u)
  · simpa using finrank_span_eq_card hu

theorem rayleighSup_values_bddBelow (q : Spatial.Operators.AlgebraicForm E)
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ energy q u) {n : ℕ} (hn : 0 < n) :
    BddBelow (rayleighSup q '' trialSubspaces (E := E) n) := by
  refine ⟨b, ?_⟩
  rintro _ ⟨V, hV, rfl⟩
  let : FiniteDimensional ℂ V := hV.1
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
  exact le_rayleighSup_of_lower_bound q hb V

theorem lower_bound_le_minmaxValue (q : Spatial.Operators.AlgebraicForm E)
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ energy q u) {n : ℕ} (hn : 0 < n)
    (htrial : (trialSubspaces (E := E) n).Nonempty) : b ≤ minmaxValue q n := by
  apply le_csInf (htrial.image _)
  rintro _ ⟨V, hV, rfl⟩
  let : FiniteDimensional ℂ V := hV.1
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
  exact le_rayleighSup_of_lower_bound q hb V

theorem minmaxValue_le_rayleighSup (q : Spatial.Operators.AlgebraicForm E)
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ energy q u) {n : ℕ} (hn : 0 < n)
    {V : Submodule ℂ E} (hV : V ∈ trialSubspaces (E := E) n) :
    minmaxValue q n ≤ rayleighSup q V :=
  csInf_le (rayleighSup_values_bddBelow q hb hn) ⟨V, hV, rfl⟩

/-- Every positive error admits a trial space uniformly below the min-max
value plus that error on its entire unit sphere. -/
theorem exists_trialSubspace_energy_lt_minmaxValue_add
    (q : Spatial.Operators.AlgebraicForm E) {n : ℕ}
    (htrial : (trialSubspaces (E := E) n).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ trialSubspaces (E := E) n,
      ∀ u : V, ‖u‖ = 1 → energy q (u : E) < minmaxValue q n + ε := by
  have hne : (rayleighSup q '' trialSubspaces (E := E) n).Nonempty := htrial.image _
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hne
    (show minmaxValue q n < minmaxValue q n + ε by linarith)
  obtain ⟨V, hV, rfl⟩ := hr
  let : FiniteDimensional ℂ V := hV.1
  exact ⟨V, hV, fun u hu => (energy_le_rayleighSup q V hu).trans_lt hrlt⟩

end SpatialVariational

end

section

/-! Physical finite trial spaces on the original momentum/number domain.
Occupation-basis infinitude and the proved dense embedding replace the
explicit translated-mollifier witnesses, with the same conclusion. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}

/-- An existing exact ultraviolet norm supplies a nonzero vector; no new
mollifier or nontriviality assumption on the one-boson space is required. -/
private theorem oneBoson_cutoff_ne_zero :
    SpatialInteraction.cutoffFormFactorL2 (dilationAmplitude (2*Real.pi)) 1 (by norm_num) ≠ 0 := by
  intro hz
  have h := normalizedInverseNormCutoffClass_norm_sq 1 (by norm_num)
  rw [hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at h
  have hp : 0 < (1:ℝ)/(2*Real.pi^2) := by positivity
  linarith

private theorem oneBosonBasis_index_nonempty (b : HilbertBasis J ℂ OneBoson) : Nonempty J := by
  classical
  by_contra hJ
  let : IsEmpty J := ⟨fun j => hJ ⟨j⟩⟩
  let g : OneBoson := SpatialInteraction.cutoffFormFactorL2 (dilationAmplitude (2*Real.pi)) 1 (by norm_num)
  have hz : b.repr g = 0 := by
    apply lp.ext
    funext j
    exact isEmptyElim j
  apply oneBoson_cutoff_ne_zero
  apply b.repr.injective
  exact hz.trans (map_zero b.repr).symm

theorem fock_not_finiteDimensional (b : HilbertBasis J ℂ OneBoson) : ¬FiniteDimensional ℂ BosonicFockSpace := by
  classical
  intro h
  let : FiniteDimensional ℂ BosonicFockSpace := h
  let : Nonempty J := oneBosonBasis_index_nonempty b
  have : Infinite (J →₀ ℕ) := inferInstance
  exact (Module.Finite.not_linearIndependent_of_infinite (R := ℂ) (occupationFockHilbertBasis b))
    (occupationFockHilbertBasis b).orthonormal.linearIndependent

theorem fiberFormDomain_dense (b : HilbertBasis J ℂ OneBoson) :
    Dense ((jointMomentumNumber b).domain : Set BosonicFockSpace) := by
  have hs : range (alphaFiberAmbient b 1) ⊆ ((jointMomentumNumber b).domain : Set BosonicFockSpace) := by
    rintro y ⟨u,rfl⟩
    have h := (alphaJointMomentumNumber_domain b 1 (by norm_num) _).mp (alphaFiberInput b 1 u).property
    exact Eq.mp (congrArg (fun x : BosonicFockSpace => x ∈ (jointMomentumNumber b).domain) (alphaFiberInput_val b 1 u)) h
  exact (alphaFiberAmbient_dense b 1 (by norm_num)).mono hs

theorem fiberFormDomain_not_finiteDimensional (b : HilbertBasis J ℂ OneBoson) :
    ¬FiniteDimensional ℂ (jointMomentumNumber b).domain := by
  intro h
  let p := (jointMomentumNumber b).domain
  let : FiniteDimensional ℂ p := h
  have hc := p.isClosed_of_finiteDimensional
  have hall : ∀ x : BosonicFockSpace, x ∈ p := by
    intro x
    have hx := fiberFormDomain_dense b x
    rw [hc.closure_eq] at hx
    exact hx
  let : FiniteDimensional ℂ BosonicFockSpace :=
    FiniteDimensional.of_surjective p.subtype (fun x => ⟨⟨x,hall x⟩,rfl⟩)
  exact fock_not_finiteDimensional b (by infer_instance)

theorem physical_fiber_trialSubspaces_nonempty (b : HilbertBasis J ℂ OneBoson) (n : ℕ) :
    (SpatialVariational.trialSubspaces (E := (jointMomentumNumber b).domain) n).Nonempty := by
  have hrank : Cardinal.aleph0 ≤ Module.rank ℂ (jointMomentumNumber b).domain := by
    apply le_of_not_gt
    intro h
    exact fiberFormDomain_not_finiteDimensional b (Module.rank_lt_aleph0_iff.mp h)
  obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_rank (R := ℂ) (M := (jointMomentumNumber b).domain)
    ((show (n : Cardinal) < Cardinal.aleph0 from Cardinal.natCast_lt_aleph0).le.trans hrank)
  exact SpatialVariational.trialSubspaces_nonempty_of_linearIndependent hu

/-- Orthonormality is in the original Fock norm, not the graph norm. -/
theorem physical_fiber_orthonormal_trial_vectors (b : HilbertBasis J ℂ OneBoson) (n : ℕ) :
    ∃ u : Fin n → (jointMomentumNumber b).domain,
      Orthonormal ℂ (fun i => (u i).val) := by
  obtain ⟨V,hV⟩ := physical_fiber_trialSubspaces_nonempty b n
  let : FiniteDimensional ℂ V := hV.1
  have hd : Module.finrank ℂ V = n := hV.2
  let B : OrthonormalBasis (Fin n) ℂ V :=
    (stdOrthonormalBasis ℂ V).reindex (finCongr hd)
  refine ⟨fun i => (B i : (jointMomentumNumber b).domain),?_⟩
  have hB := B.orthonormal
  rw [orthonormal_iff_ite] at hB ⊢
  intro i j
  exact hB i j

end Spatial.Bosons

end
end

section

/-! Physical ambient-norm pullbacks and finite trial spaces on the original
common domains. Graph norms are used for closedness, never for min-max
normalization. Trial existence uses the recorded density/dimension argument. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}

/-- Avoid reducing a concrete closed-graph representation in the kernel. -/
private theorem graphLift_inclusion_ambient
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : E →ₗ.[ℂ] F) (hA : A.IsClosed) (p : Submodule ℂ E)
    (hp : p ≤ A.domain) (u : p) :
    graphInclusion A hA ((graphLift A hA).comp (Submodule.inclusion hp) u) = u.val :=
  graphInclusion_lift A hA (Submodule.inclusion hp u)

def fullPhysicalGraphLift (α : ℝ) (hα : 1 ≤ α) : freeFormOperator.domain →ₗ[ℂ] AlphaFullFormDomain α :=
  (graphLift (alphaFullFormOperator α) (alphaFullFormOperator_closed α)).comp
    (Submodule.inclusion (p := freeFormOperator.domain) (p' := (alphaFullFormOperator α).domain) (by
      intro x hx
      rw [alphaFullFormOperator_domain α (by linarith)]
      exact hx))

def fiberPhysicalGraphLift (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) :
    (jointMomentumNumber b).domain →ₗ[ℂ] AlphaMomentumNumberGraph b α :=
  (graphLift (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)).comp
    (Submodule.inclusion (p := (jointMomentumNumber b).domain) (p' := (alphaJointMomentumNumber b α).domain) (by
      intro x hx
      exact (alphaJointMomentumNumber_domain b α (by linarith) x).mpr hx))

@[simp] theorem fullPhysicalGraphLift_ambient (α : ℝ) (hα : 1 ≤ α) (u : freeFormOperator.domain) :
    alphaFullPhysicalInclusion α (fullPhysicalGraphLift α hα u) = u.val := rfl

@[simp] theorem fiberPhysicalGraphLift_ambient (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber b).domain) :
    alphaFiberAmbient b α (fiberPhysicalGraphLift b α hα u) = u.val :=
  graphLift_inclusion_ambient (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) (jointMomentumNumber b).domain
    (by intro x hx; exact (alphaJointMomentumNumber_domain b α (by linarith) x).mpr hx) u

/-- These are inherited physical norms, as verified by definitional equality. -/
theorem fullPhysicalDomain_norm (u : freeFormOperator.domain) : ‖u‖ = ‖u.val‖ := rfl

theorem fiberPhysicalDomain_norm (b : HilbertBasis J ℂ OneBoson) (u : (jointMomentumNumber b).domain) :
    ‖u‖ = ‖u.val‖ := rfl

local notation "cv" => dilationAmplitude (2*Real.pi)
local notation "qFull" => weightedFullAlphaHamiltonianForm unitConfigurationWeight unitConfigurationWeight_measurable
  (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "qFiber" => weightedFiberHamiltonianForm unitConfigurationWeight unitConfigurationWeight_measurable
  (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation

def fullSpacePhysicalForm (α : ℝ) (hα : 1 ≤ α) : AlgebraicForm freeFormOperator.domain :=
  ((qFull α hα (-cv)).comp (fullPhysicalGraphLift α hα)).compl₂ (fullPhysicalGraphLift α hα)

def zeroMomentumPhysicalForm (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) :
    AlgebraicForm (jointMomentumNumber b).domain :=
  ((qFiber b unitConfigurationWeight_covariance α hα (-cv)).comp
    (fiberPhysicalGraphLift b α hα)).compl₂ (fiberPhysicalGraphLift b α hα)

@[simp] theorem fullSpacePhysicalForm_apply (α : ℝ) (hα : 1 ≤ α) (u v : freeFormOperator.domain) :
    fullSpacePhysicalForm α hα u v = qFull α hα (-cv)
      (fullPhysicalGraphLift α hα u) (fullPhysicalGraphLift α hα v) := rfl

@[simp] theorem zeroMomentumPhysicalForm_apply (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (u v : (jointMomentumNumber b).domain) :
    zeroMomentumPhysicalForm b α hα u v = qFiber b unitConfigurationWeight_covariance α hα (-cv)
      (fiberPhysicalGraphLift b α hα u) (fiberPhysicalGraphLift b α hα v) := rfl

theorem fullSpacePhysicalForm_hermitian (α : ℝ) (hα : 1 ≤ α) (u v : freeFormOperator.domain) :
    fullSpacePhysicalForm α hα u v = star (fullSpacePhysicalForm α hα v u) :=
  weightedFullAlphaHamiltonianForm_hermitian unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα (-cv) _ _

theorem zeroMomentumPhysicalForm_hermitian (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (u v : (jointMomentumNumber b).domain) :
    zeroMomentumPhysicalForm b α hα u v = star (zeroMomentumPhysicalForm b α hα v u) :=
  weightedFiberHamiltonianForm_hermitian unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation b
      unitConfigurationWeight_covariance α hα (-cv) _ _

theorem zeroMomentumPhysicalForm_semibounded (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) :
    ∃ C : ℝ, ∀ u : (jointMomentumNumber b).domain, C*‖u‖^2 ≤ SpatialVariational.energy (zeroMomentumPhysicalForm b α hα) u := by
  let C := -(weightedFiberInteractionRemainder unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation b
      unitConfigurationWeight_covariance (-cv)+1)
  refine ⟨C,?_⟩
  intro u
  have h := weightedFiberHamiltonianForm_bounded_below unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation b
      unitConfigurationWeight_covariance α hα (-cv) (fiberPhysicalGraphLift b α hα u)
  rw [fiberPhysicalGraphLift_ambient] at h
  change C * ‖u.val‖^2 ≤ (zeroMomentumPhysicalForm b α hα u u).re
  exact h

/-- Both the real supremum and infimum in the variational definition have
nonempty bounded defining sets; no spectral discreteness is assumed. -/
theorem zeroMomentumPhysicalForm_minmax_bounds (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (n : ℕ) (hn : 0 < n) :
    ∃ B : ℝ, ∃ V ∈ SpatialVariational.trialSubspaces (E := (jointMomentumNumber b).domain) n,
      (SpatialVariational.unitEnergySet (zeroMomentumPhysicalForm b α hα) V).Nonempty ∧
      BddAbove (SpatialVariational.unitEnergySet (zeroMomentumPhysicalForm b α hα) V) ∧
      B ≤ SpatialVariational.minmaxValue (zeroMomentumPhysicalForm b α hα) n ∧
      SpatialVariational.minmaxValue (zeroMomentumPhysicalForm b α hα) n ≤
        SpatialVariational.rayleighSup (zeroMomentumPhysicalForm b α hα) V := by
  obtain ⟨B,hB⟩ := zeroMomentumPhysicalForm_semibounded b α hα
  obtain ⟨V,hV⟩ := physical_fiber_trialSubspaces_nonempty b n
  let : FiniteDimensional ℂ V := hV.1
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
  refine ⟨B,V,hV,?_,?_,?_,?_⟩
  · exact SpatialVariational.unitEnergySet_nonempty _ _
  · exact SpatialVariational.unitEnergySet_bddAbove _ _
  · exact SpatialVariational.lower_bound_le_minmaxValue _ hB hn (physical_fiber_trialSubspaces_nonempty b n)
  · exact SpatialVariational.minmaxValue_le_rayleighSup _ hB hn hV

/-- Approximate trial spaces normalize with the actual ambient Fock norm. -/
theorem zeroMomentumPhysicalForm_approximate_trial (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ SpatialVariational.trialSubspaces (E := (jointMomentumNumber b).domain) n,
      ∀ u : V, ‖u‖ = 1 → SpatialVariational.energy (zeroMomentumPhysicalForm b α hα) (u : (jointMomentumNumber b).domain) <
        SpatialVariational.minmaxValue (zeroMomentumPhysicalForm b α hα) n + ε :=
  SpatialVariational.exists_trialSubspace_energy_lt_minmaxValue_add (zeroMomentumPhysicalForm b α hα)
    (physical_fiber_trialSubspaces_nonempty b n) hε

end Spatial.Bosons

end
end
