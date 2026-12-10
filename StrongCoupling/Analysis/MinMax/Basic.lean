module

public import MathPhys.Analysis.Forms.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Min–max values in the ambient norm

Trial spaces are finite-dimensional subspaces of the form domain with its
inherited Hilbert norm. A form need only be continuous on each trial space.
The index is the dimension of the space, so the ground level is indexed by one.
-/

@[expose] public section

set_option autoImplicit false

open Metric MathPhys MathPhys.Form
open scoped Topology InnerProductSpace

namespace StrongCoupling.MinMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem hermitian_apply_self (q : Form E)
    (hq : q.IsHermitian) (u : E) :
    q u u = (diagonal q u : ℂ) := by
  apply Complex.ext
  · rfl
  · change (q u u).im = 0
    have h := congrArg Complex.im (hq u u)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith

/-- Unit-vector energies in a trial subspace. -/
def unitEnergySet (q : Form E) (V : Submodule ℂ E) : Set ℝ :=
  (fun u : V => diagonal q (u : E)) '' sphere (0 : V) 1

/-- The Rayleigh supremum of a trial subspace. The extrema lemmas below
establish nonemptiness and boundedness before using its order properties. -/
noncomputable def rayleighSup (q : Form E)
    (V : Submodule ℂ E) : ℝ := sSup (unitEnergySet q V)

/-- The finite-dimensional trial subspaces of dimension `n`. -/
def trialSubspaces (n : ℕ) : Set (Submodule ℂ E) :=
  {V | FiniteDimensional ℂ V ∧ Module.finrank ℂ V = n}

/-- The real min-max value, with the first index equal to one. -/
noncomputable def value (q : Form E) (n : ℕ) : ℝ :=
  sInf (rayleighSup q '' trialSubspaces (E := E) n)

/-- Finite-dimensional restrictions of an algebraic sesquilinear diagonal
are continuous, even when the form on the ambient domain is unbounded. -/
theorem continuous_diagonal_restrict (q : Form E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] :
    Continuous (fun u : V => diagonal q (u : E)) := by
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

theorem unitEnergySet_bddAbove (q : Form E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] : BddAbove (unitEnergySet q V) :=
  (isCompact_sphere (0 : V) 1).bddAbove_image (continuous_diagonal_restrict q V).continuousOn

theorem unitEnergySet_nonempty (q : Form E)
    (V : Submodule ℂ E) [Nontrivial V] : (unitEnergySet q V).Nonempty :=
  (NormedSpace.sphere_nonempty.mpr zero_le_one).image _

theorem diagonal_le_rayleighSup (q : Form E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {u : V} (hu : ‖u‖ = 1) :
    diagonal q (u : E) ≤ rayleighSup q V := by
  apply le_csSup (unitEnergySet_bddAbove q V)
  exact ⟨u, by simpa only [mem_sphere_iff_norm, sub_zero] using hu, rfl⟩

/-- A lower form bound gives the same lower bound for each nontrivial
finite-dimensional trial supremum. -/
theorem le_rayleighSup_of_lower_bound (q : Form E)
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ diagonal q u)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] [Nontrivial V] :
    b ≤ rayleighSup q V := by
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : V))).mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have hu' : ‖u‖ = 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using hu
  have h := hb (u : E)
  have hnorm : ‖(u : E)‖ = 1 := hu'
  rw [hnorm, one_pow, mul_one] at h
  exact h.trans (diagonal_le_rayleighSup q V hu')

/-- Independent vectors supply an admissible trial space; no spectral
information is required. -/
theorem trialSubspaces_nonempty_of_linearIndependent {n : ℕ} {u : Fin n → E}
    (hu : LinearIndependent ℂ u) : (trialSubspaces (E := E) n).Nonempty := by
  refine ⟨Submodule.span ℂ (Set.range u), ?_, ?_⟩
  · exact Module.Finite.span_of_finite ℂ (Set.finite_range u)
  · simpa using finrank_span_eq_card hu

theorem rayleighSup_values_bddBelow (q : Form E)
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ diagonal q u) {n : ℕ} (hn : 0 < n) :
    BddBelow (rayleighSup q '' trialSubspaces (E := E) n) := by
  refine ⟨b, ?_⟩
  rintro _ ⟨V, hV, rfl⟩
  let : FiniteDimensional ℂ V := hV.1
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
  exact le_rayleighSup_of_lower_bound q hb V

theorem lower_bound_le_value (q : Form E)
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ diagonal q u) {n : ℕ} (hn : 0 < n)
    (htrial : (trialSubspaces (E := E) n).Nonempty) : b ≤ value q n := by
  apply le_csInf (htrial.image _)
  rintro _ ⟨V, hV, rfl⟩
  let : FiniteDimensional ℂ V := hV.1
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
  exact le_rayleighSup_of_lower_bound q hb V

theorem value_le_rayleighSup (q : Form E)
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ diagonal q u) {n : ℕ} (hn : 0 < n)
    {V : Submodule ℂ E} (hV : V ∈ trialSubspaces (E := E) n) :
    value q n ≤ rayleighSup q V :=
  csInf_le (rayleighSup_values_bddBelow q hb hn) ⟨V, hV, rfl⟩

/-- Every positive error admits a trial space uniformly below the min-max
value plus that error on its entire unit sphere. -/
theorem exists_trialSubspace_energy_lt_value_add
    (q : Form E) {n : ℕ}
    (htrial : (trialSubspaces (E := E) n).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ trialSubspaces (E := E) n,
      ∀ u : V, ‖u‖ = 1 → diagonal q (u : E) < value q n + ε := by
  have hne : (rayleighSup q '' trialSubspaces (E := E) n).Nonempty := htrial.image _
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hne
    (show value q n < value q n + ε by linarith)
  obtain ⟨V, hV, rfl⟩ := hr
  let : FiniteDimensional ℂ V := hV.1
  exact ⟨V, hV, fun u hu => (diagonal_le_rayleighSup q V hu).trans_lt hrlt⟩

/-- A bound on the whole unit sphere bounds the Rayleigh supremum. -/
theorem rayleighSup_le_of_unit_bound (q : Form E)
    (V : Submodule ℂ E) [Nontrivial V] {M : ℝ}
    (h : ∀ u : V, ‖u‖ = 1 → diagonal q (u : E) ≤ M) : rayleighSup q V ≤ M := by
  apply csSup_le (unitEnergySet_nonempty q V)
  rintro _ ⟨u, hu, rfl⟩
  apply h u
  simpa only [mem_sphere_iff_norm, sub_zero] using hu

/-- Pointwise form order preserves each finite-dimensional Rayleigh supremum. -/
theorem rayleighSup_mono {q₁ q₂ : Form E}
    (h : ∀ u, diagonal q₁ u ≤ diagonal q₂ u)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] [Nontrivial V] :
    rayleighSup q₁ V ≤ rayleighSup q₂ V := by
  apply rayleighSup_le_of_unit_bound q₁ V
  intro u hu
  exact (h (u : E)).trans (diagonal_le_rayleighSup q₂ V hu)

/-- Form order preserves the nth variational value on the same domain. -/
theorem value_mono {q₁ q₂ : Form E}
    {b : ℝ} (hb : ∀ u, b * ‖u‖ ^ 2 ≤ diagonal q₁ u)
    {n : ℕ} (hn : 0 < n) (htrial : (trialSubspaces (E := E) n).Nonempty)
    (h : ∀ u, diagonal q₁ u ≤ diagonal q₂ u) : value q₁ n ≤ value q₂ n := by
  apply le_csInf (htrial.image _)
  rintro _ ⟨V, hV, rfl⟩
  let : FiniteDimensional ℂ V := hV.1
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; exact hn)
  exact (value_le_rayleighSup q₁ hb hn hV).trans (rayleighSup_mono h V)

end StrongCoupling.MinMax
