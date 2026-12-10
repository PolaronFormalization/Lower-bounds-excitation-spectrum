module

public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.Test

/-!
# Spatial translations on Hᵐ(ℝ³)

Translation commutes with all derivative coordinates and preserves the graph norm.
Translation orbits are continuous.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

namespace Test

lemma toLp_translate (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ³)
    (φ : Test) : toLp p (translate a φ) = lpTranslation p a (toLp p φ) := by
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure ℝ³) a).quasiMeasurePreserving.ae (toLp_ae p φ)
  filter_upwards [toLp_ae p (translate a φ), lpTranslation_ae p a (toLp p φ), hpull]
    with x ht hT hφ
  exact ht.trans (hφ.symm.trans hT.symm)

lemma coordinateDerivative_translate (j : Fin 3) (a : ℝ³)
    (φ : Test) :
    coordinateDerivative j (translate a φ) = translate a (coordinateDerivative j φ) := by
  apply Subtype.ext
  ext x
  change fderiv ℝ (fun y => φ.val (y - a)) x (axis j) =
    fderiv ℝ φ.val (x - a) (axis j)
  rw [fderiv_comp_sub a]

lemma iteratedCoordinateDerivative_translate {n : ℕ} (j : Fin n → Fin 3)
    (a : ℝ³) (φ : Test) :
    iteratedCoordinateDerivative j (translate a φ) =
      translate a (iteratedCoordinateDerivative j φ) := by
  apply Subtype.ext
  ext x
  simp only [iteratedCoordinateDerivative_apply, translate_apply]
  change iteratedFDeriv ℝ n (fun y => φ.val (y - a)) x
      (fun i => axis (j i)) =
    iteratedFDeriv ℝ n φ.val (x - a) (fun i => axis (j i))
  rw [iteratedFDeriv_comp_sub]

end Test

lemma testDerivative_translate {m : ℕ} (β : MultiIndex m)
    (a : ℝ³) (φ : Test) :
    testDerivative β (Test.translate a φ) =
      Test.translate a (testDerivative β φ) :=
  Test.iteratedCoordinateDerivative_translate _ _ _

/-- Translation shifts from the second inner-product argument to the first with opposite sign. -/
lemma lpTranslation_two_inner (a : ℝ³) (u v : L²₃) :
    ⟪u, lpTranslation 2 a v⟫_ℂ = ⟪lpTranslation 2 (-a) u, v⟫_ℂ := by
  have h := (lpTranslation 2 a).inner_map_map (lpTranslation 2 (-a) u) v
  rw [lpTranslation_neg_right] at h
  exact h

/-- Equivalence packaging for the translation, with its already verified inverse. -/
def lpTranslationTwoEquiv (a : ℝ³) :
    L²₃ ≃ₗᵢ[ℂ] L²₃ :=
  LinearIsometryEquiv.ofSurjective (lpTranslation 2 a)
    (fun u => ⟨lpTranslation 2 (-a) u, lpTranslation_neg_right 2 a u⟩)

/-- Coordinatewise translation on the finite Hilbert product. -/
def ambientTranslation (m : ℕ) (a : ℝ³) :
    Ambient m ≃ₗᵢ[ℂ] Ambient m :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ : MultiIndex m => lpTranslationTwoEquiv a)

@[simp] lemma ambientTranslation_apply (m : ℕ) (a : ℝ³)
    (g : Ambient m) (β : MultiIndex m) :
    ambientTranslation m a g β = lpTranslation 2 a (g β) := rfl

/-- Every translated coordinate still satisfies precisely the weak-derivative identities. -/
lemma ambientTranslation_mem {m : ℕ} (a : ℝ³)
    {g : Ambient m} (hg : g ∈ weakGraph m) :
    ambientTranslation m a g ∈ weakGraph m := by
  apply (mem_weakGraph_iff _).mpr
  intro β φ
  simp only [ambientTranslation_apply]
  rw [lpTranslation_two_inner, lpTranslation_two_inner]
  have h := (mem_weakGraph_iff g).mp hg β (Test.translate (-a) φ)
  rw [testDerivative_translate, Test.toLp_translate,
    Test.toLp_translate] at h
  exact h

/-- The Sobolev graph is invariant under represented translations. -/
def translate (m : ℕ) (a : ℝ³) :
    WeakSpace m →ₗᵢ[ℂ] WeakSpace m where
  toFun g := ⟨ambientTranslation m a g.val, ambientTranslation_mem a g.property⟩
  map_add' g h := by
    apply Subtype.ext
    exact (ambientTranslation m a).map_add g.val h.val
  map_smul' c g := by
    apply Subtype.ext
    exact (ambientTranslation m a).map_smul c g.val
  norm_map' g := (ambientTranslation m a).norm_map g.val

@[simp] lemma translate_coordinate (m : ℕ) (a : ℝ³)
    (g : WeakSpace m) (β : MultiIndex m) :
    (translate m a g).val β = lpTranslation 2 a (g.val β) := rfl

lemma translate_zeroth (m : ℕ) (a : ℝ³)
    (g : WeakSpace m) :
    (translate m a g).val (MultiIndex.zero m) =
      lpTranslation 2 a (g.val (MultiIndex.zero m)) := rfl

lemma translate_norm (m : ℕ) (a : ℝ³)
    (g : WeakSpace m) : ‖translate m a g‖ = ‖g‖ :=
  (translate m a).norm_map g

@[simp] lemma translate_zero (m : ℕ) (g : WeakSpace m) :
    translate m 0 g = g := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext β
  exact lpTranslation_zero 2 (g.val β)

lemma translate_add (m : ℕ) (a b : ℝ³)
    (g : WeakSpace m) :
    translate m a (translate m b g) = translate m (a + b) g := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext β
  exact lpTranslation_add 2 a b (g.val β)

@[simp] lemma translate_neg_left (m : ℕ) (a : ℝ³)
    (g : WeakSpace m) : translate m (-a) (translate m a g) = g := by
  rw [translate_add, neg_add_cancel, translate_zero]

@[simp] lemma translate_neg_right (m : ℕ) (a : ℝ³)
    (g : WeakSpace m) : translate m a (translate m (-a) g) = g := by
  rw [translate_add, add_neg_cancel, translate_zero]

lemma continuous_ambientTranslation_orbit (m : ℕ) (g : Ambient m) :
    Continuous (fun a => ambientTranslation m a g) := by
  change Continuous (fun a => WithLp.toLp 2 (fun β : MultiIndex m =>
    lpTranslation 2 a (g β)))
  apply (PiLp.continuous_toLp 2 (fun _ : MultiIndex m => L²₃)).comp
  apply continuous_pi
  intro β
  exact continuous_lpTranslation_orbit 2 (by norm_num) (g β)

/-- Finite-product continuity gives continuity in the exact Sobolev graph norm. -/
lemma continuous_translate_orbit (m : ℕ) (g : WeakSpace m) :
    Continuous (fun a => translate m a g) :=
  (continuous_ambientTranslation_orbit m g.val).subtype_mk
    (fun a => ambientTranslation_mem a g.property)

end StrongCoupling.Analysis.Sobolev
