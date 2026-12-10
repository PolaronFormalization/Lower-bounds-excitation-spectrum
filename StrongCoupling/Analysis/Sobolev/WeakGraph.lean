module

public import StrongCoupling.Analysis.Sobolev.Test
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The closed weak derivative graph Hᵐ(ℝ³)

Each coordinate is a complex L² class. The distributional identities are closed
linear equations in the Hilbert product. The zeroth coordinate determines all the
others.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open MeasureTheory Finset Set
open scoped Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- The exact finite multiindex set of the weak Sobolev graph. -/
def MultiIndex (m : ℕ) := {β : Fin 3 → ℕ // ∑ j, β j ≤ m}

lemma MultiIndex.coordinate_le {m : ℕ} (β : MultiIndex m) (j : Fin 3) :
    β.val j ≤ m :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (β.val i)) (Finset.mem_univ j)).trans
    β.property

instance (m : ℕ) : Finite (MultiIndex m) := by
  apply Finite.of_injective
    (fun β : MultiIndex m => fun j : Fin 3 =>
      (⟨β.val j, Nat.lt_succ_of_le (β.coordinate_le j)⟩ : Fin (m + 1)))
  intro β γ h
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun h j)

instance (m : ℕ) : Fintype (MultiIndex m) := Fintype.ofFinite _

def MultiIndex.zero (m : ℕ) : MultiIndex m := ⟨fun _ => 0, by simp⟩

def MultiIndex.degree {m : ℕ} (β : MultiIndex m) : ℕ := ∑ j, β.val j

/-- A canonical word lists the coordinate directions in increasing order. -/
def MultiIndex.word {m : ℕ} (β : MultiIndex m) : List (Fin 3) :=
  List.replicate (β.val 0) 0 ++ List.replicate (β.val 1) 1 ++ List.replicate (β.val 2) 2

lemma MultiIndex.word_length {m : ℕ} (β : MultiIndex m) :
    β.word.length = β.degree := by
  simp [MultiIndex.word, MultiIndex.degree, Fin.sum_univ_three, add_assoc]

/-- The compact test derivative associated with the canonical coordinate word. -/
def testDerivative {m : ℕ} (β : MultiIndex m) (φ : Test) :
    Test :=
  Test.iteratedCoordinateDerivative β.word.get φ

/-- The Hilbert product, carrying the sum of squared coordinate norms. -/
abbrev Ambient (m : ℕ) := PiLp 2 (fun _ : MultiIndex m => L²₃)

/-- The weak derivative equation is a continuous complex linear functional. -/
def weakFunctional {m : ℕ} (β : MultiIndex m) (φ : Test) :
    Ambient m →L[ℂ] ℂ :=
  (innerSL ℂ (Test.toLp 2 φ)).comp
      (PiLp.proj 2 (fun _ : MultiIndex m => L²₃) β) -
    ((-1 : ℂ) ^ β.degree) •
      (innerSL ℂ (Test.toLp 2 (testDerivative β φ))).comp
        (PiLp.proj 2 (fun _ : MultiIndex m => L²₃)
          (MultiIndex.zero m))

lemma weakFunctional_apply {m : ℕ} (β : MultiIndex m)
    (φ : Test) (g : Ambient m) :
    weakFunctional β φ g =
      ⟪Test.toLp 2 φ, g β⟫_ℂ - (-1 : ℂ) ^ β.degree *
        ⟪Test.toLp 2 (testDerivative β φ),
          g (MultiIndex.zero m)⟫_ℂ := rfl

/-- All weak derivative identities, imposed as the intersection of their continuous kernels. -/
def weakGraph (m : ℕ) : Submodule ℂ (Ambient m) :=
  ⨅ β : MultiIndex m, ⨅ φ : Test, (weakFunctional β φ).ker

lemma mem_weakGraph_iff {m : ℕ} (g : Ambient m) :
    g ∈ weakGraph m ↔ ∀ β : MultiIndex m, ∀ φ : Test,
      ⟪Test.toLp 2 φ, g β⟫_ℂ = (-1 : ℂ) ^ β.degree *
        ⟪Test.toLp 2 (testDerivative β φ),
          g (MultiIndex.zero m)⟫_ℂ := by
  simp [weakGraph, weakFunctional_apply, sub_eq_zero]

lemma isClosed_weakGraph (m : ℕ) : IsClosed (weakGraph m : Set (Ambient m)) := by
  simp only [weakGraph, Submodule.coe_iInf]
  exact isClosed_iInter (fun β => isClosed_iInter (fun φ =>
    (weakFunctional β φ).isClosed_ker))

/-- The represented complex weak Sobolev space. -/
abbrev WeakSpace (m : ℕ) := weakGraph m

instance (m : ℕ) : CompleteSpace (WeakSpace m) :=
  (isClosed_weakGraph m).completeSpace_coe

lemma weakSpace_norm_sq (m : ℕ) (g : WeakSpace m) :
    ‖g‖ ^ 2 = ∑ β : MultiIndex m, ‖g.val β‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ g.val

lemma weakSpace_zero_of_zeroth_zero {m : ℕ} (g : WeakSpace m)
    (hg : g.val (MultiIndex.zero m) = 0) : g = 0 := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext β
  change g.val β = (0 : L²₃)
  apply (Test.denseRange_toLp 2 (by norm_num)).eq_zero_of_inner_right ℂ
  intro φ
  have heq := (mem_weakGraph_iff g.val).mp g.property β φ
  simpa [hg] using heq

/-- Weak derivatives of every admitted order are unique for a fixed zeroth coordinate. -/
lemma weakSpace_zeroth_injective (m : ℕ) :
    Function.Injective (fun g : WeakSpace m => g.val (MultiIndex.zero m)) := by
  intro g h hzero
  apply sub_eq_zero.mp
  apply weakSpace_zero_of_zeroth_zero
  change g.val (MultiIndex.zero m) - h.val (MultiIndex.zero m) = 0
  exact sub_eq_zero.mpr hzero

/-- Real-linear conjugation on the `L²` classes. -/
def l2Conjugation : L²₃ →L[ℝ] L²₃ :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

lemma l2Conjugation_ae (u : L²₃) :
    l2Conjugation u =ᵐ[volume] fun x => star (u x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u

/-- Coordinatewise fixed-conjugation equations, linear over the reals. -/
def realityFunctional {m : ℕ} (β : MultiIndex m) :
    Ambient m →L[ℝ] L²₃ :=
  (l2Conjugation - ContinuousLinearMap.id ℝ L²₃).comp
    (PiLp.proj 2 (fun _ : MultiIndex m => L²₃) β)

/-- The real weak Sobolev space is the fixed-conjugation part of the complex graph. -/
def realWeakGraph (m : ℕ) : Submodule ℝ (Ambient m) :=
  (weakGraph m).restrictScalars ℝ ⊓
    ⨅ β : MultiIndex m, (realityFunctional β).ker

lemma mem_realWeakGraph_iff {m : ℕ} (g : Ambient m) :
    g ∈ realWeakGraph m ↔ g ∈ weakGraph m ∧
      ∀ β : MultiIndex m, l2Conjugation (g β) = g β := by
  simp [realWeakGraph, realityFunctional, sub_eq_zero]

lemma isClosed_realWeakGraph (m : ℕ) :
    IsClosed (realWeakGraph m : Set (Ambient m)) := by
  simp only [realWeakGraph, Submodule.coe_inf, Submodule.coe_iInf,
    Submodule.coe_restrictScalars]
  exact (isClosed_weakGraph m).inter
    (isClosed_iInter (fun β => (realityFunctional β).isClosed_ker))

abbrev RealWeakSpace (m : ℕ) := realWeakGraph m

instance (m : ℕ) : CompleteSpace (RealWeakSpace m) :=
  (isClosed_realWeakGraph m).completeSpace_coe

lemma realWeakSpace_norm_sq (m : ℕ) (g : RealWeakSpace m) :
    ‖g‖ ^ 2 = ∑ β : MultiIndex m, ‖g.val β‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ g.val

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- Coordinatewise strong L² convergence implies convergence in the finite Hilbert product. -/
theorem ambient_tendsto_of_coordinates {m : ℕ}
    (g : ℕ → Ambient m) (v : MultiIndex m → L²₃)
    (hv : ∀ β, Tendsto (fun n => g n β) atTop (𝓝 (v β))) :
    Tendsto g atTop (𝓝 (WithLp.toLp 2 v)) := by
  have ht := ((PiLp.continuous_toLp 2
    (fun _ : MultiIndex m => L²₃)).tendsto v).comp
      (tendsto_pi_nhds.mpr hv)
  exact ht

/-- Closedness of the weak graph supplies the limit and
strong Hᵐ convergence from its individual strong L² coordinate limits. -/
theorem exists_weakSpace_coordinate_limit {m : ℕ}
    (g : ℕ → WeakSpace m) (v : MultiIndex m → L²₃)
    (hv : ∀ β, Tendsto (fun n => (g n).val β) atTop (𝓝 (v β))) :
    ∃ f : WeakSpace m, (∀ β, f.val β = v β) ∧ Tendsto g atTop (𝓝 f) := by
  have ht := ambient_tendsto_of_coordinates (fun n => (g n).val) v hv
  have hmem : WithLp.toLp 2 v ∈ weakGraph m :=
    (isClosed_weakGraph m).mem_of_tendsto ht
      (Eventually.of_forall (fun n => (g n).property))
  refine ⟨⟨WithLp.toLp 2 v, hmem⟩, fun _ => rfl, ?_⟩
  exact tendsto_subtype_rng.mpr ht

end StrongCoupling.Analysis.Sobolev
