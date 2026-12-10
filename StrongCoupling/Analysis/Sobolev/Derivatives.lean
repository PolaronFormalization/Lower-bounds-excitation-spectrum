module

public import StrongCoupling.Analysis.Sobolev.Test
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.OfFn

/-!
# Iterated derivatives of compact tests

Schwartz differentiation preserves compact support. Commuting adjacent coordinate
derivatives shows that the order of a coordinate word does not affect its value.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open scoped ContDiff
namespace ContDiffAt
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluation in a constant direction commutes with differentiation of the first derivative.
Only the stated twice differentiability at the point is used. -/
lemma fderiv_apply_direction_eq_iteratedFDeriv_two {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hdf (differentiableAt_const v)]
  simp

/-- Mixed ordinary real directional derivatives commute under the precise `C²` hypothesis. -/
lemma directional_fderiv_comm {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w =
      fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  rw [fderiv_apply_direction_eq_iteratedFDeriv_two hf v w, fderiv_apply_direction_eq_iteratedFDeriv_two hf w v]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq w v

lemma iteratedFDeriv_two_swap_directions {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    iteratedFDeriv ℝ 2 f x ![v, w] = iteratedFDeriv ℝ 2 f x ![w, v] :=
  IsSymmSndFDerivAt.iteratedFDeriv_cons (hf := hf.isSymmSndFDerivAt (by norm_num))

end ContDiffAt

namespace StrongCoupling.Analysis.Sobolev

/-- For a function of class C² at a point, coordinate derivatives commute at that point. -/
lemma mixed_coordinate_derivatives_comm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ³ → F}
    {x : ℝ³} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ f y (axis i)) x (axis j) =
      fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i) :=
  hf.directional_fderiv_comm _ _

namespace Test

/-- The represented compact-test operators commute, with equality in the Schwartz subtype. -/
lemma directionalDerivative_comm (v w : ℝ³) (f : Test) :
    directionalDerivative v (directionalDerivative w f) =
      directionalDerivative w (directionalDerivative v f) := by
  apply Subtype.ext
  ext x
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x v =
    fderiv ℝ (fun y => fderiv ℝ f.val y v) x w
  exact ContDiffAt.directional_fderiv_comm
    ((f.val.smooth 2).contDiffAt (x := x)) w v

lemma coordinateDerivative_comm (i j : Fin 3) (f : Test) :
    coordinateDerivative i (coordinateDerivative j f) =
      coordinateDerivative j (coordinateDerivative i f) :=
  directionalDerivative_comm (axis i) (axis j) f

/-- Swapping two coordinate directions agrees with the iterated Schwartz derivative interface. -/
lemma iteratedCoordinateDerivative_two_swap (i j : Fin 3) (f : Test) :
    iteratedCoordinateDerivative ![i, j] f = iteratedCoordinateDerivative ![j, i] f := by
  apply Subtype.ext
  ext x
  simp only [iteratedCoordinateDerivative_apply]
  have he := ContDiffAt.iteratedFDeriv_two_swap_directions ((f.val.smooth 2).contDiffAt (x := x))
    (axis i) (axis j)
  convert he using 1 <;> congr 1 <;> ext k <;> fin_cases k <;> rfl

end Test
end StrongCoupling.Analysis.Sobolev

open scoped ContDiff

namespace ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An ordered word of ordinary real directional derivatives, acting on functions. -/
def orderedDirectionalDerivative : List E → (E → F) → E → F
  | [], f => f
  | v :: w, f => fun x => fderiv ℝ (orderedDirectionalDerivative w f) x v

/-- Applying a finite word consumes precisely its length in differentiability order. -/
lemma orderedDirectionalDerivative_contDiff {m : ℕ} {f : E → F} (hf : ContDiff ℝ m f)
    (w : List E) (k : ℕ) (horder : w.length + k ≤ m) :
    ContDiff ℝ k (orderedDirectionalDerivative w f) := by
  induction w generalizing k with
  | nil =>
    exact hf.of_le (by exact_mod_cast (by simpa using horder : k ≤ m))
  | cons v w ih =>
    have ht : ContDiff ℝ (k + 1 : ℕ) (orderedDirectionalDerivative w f) :=
      ih (k + 1) (by simp only [List.length_cons] at horder; omega)
    have hd : ContDiff ℝ k (fderiv ℝ (orderedDirectionalDerivative w f)) :=
      ht.fderiv_right (by simp)
    exact hd.clm_apply contDiff_const

/-- Permuting a word is valid through the stated finite differentiability order.
The adjacent-swap step uses only the `C²` regularity remaining after the tail. -/
lemma orderedDirectionalDerivative_perm {m : ℕ} {f : E → F} {w₁ w₂ : List E}
    (hp : w₁.Perm w₂) (hf : ContDiff ℝ m f) (horder : w₁.length ≤ m) :
    orderedDirectionalDerivative w₁ f = orderedDirectionalDerivative w₂ f := by
  revert horder
  induction hp using List.Perm.recOnSwap' with
  | nil => intro _; rfl
  | @cons v w₁ w₂ hp ih =>
    intro horder
    have he := ih (by simp only [List.length_cons] at horder; omega)
    exact congrArg (fun q : E → F => fun x => fderiv ℝ q x v) he
  | @swap' v w w₁ w₂ hp ih =>
    intro horder
    have he := ih (by simp only [List.length_cons] at horder; omega)
    have ht : ContDiff ℝ 2 (orderedDirectionalDerivative w₁ f) :=
      hf.orderedDirectionalDerivative_contDiff w₁ 2
        (by simp only [List.length_cons] at horder; omega)
    calc
      orderedDirectionalDerivative (w :: v :: w₁) f =
          orderedDirectionalDerivative (v :: w :: w₁) f := by
        funext x
        exact (ht.contDiffAt (x := x)).directional_fderiv_comm v w
      _ = orderedDirectionalDerivative (v :: w :: w₂) f := by
        simp only [orderedDirectionalDerivative]
        rw [he]
  | @trans w₁ w₂ w₃ hp₁ hp₂ ih₁ ih₂ =>
    intro horder
    exact (ih₁ horder).trans (ih₂ (by simpa only [← hp₁.length_eq] using horder))

end ContDiff

namespace StrongCoupling.Analysis.Sobolev

/-- Coordinate words use the Euclidean momentum axes and ordinary real derivatives. -/
def coordinateWordDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : List (Fin 3)) (f : ℝ³ → F) : ℝ³ → F :=
  ContDiff.orderedDirectionalDerivative (w.map axis) f

lemma coordinateWordDerivative_contDiff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {f : ℝ³ → F} (hf : ContDiff ℝ m f)
    (w : List (Fin 3)) (k : ℕ) (horder : w.length + k ≤ m) :
    ContDiff ℝ k (coordinateWordDerivative w f) :=
  hf.orderedDirectionalDerivative_contDiff _ _ (by simpa using horder)

lemma coordinateWordDerivative_perm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {f : ℝ³ → F} {w₁ w₂ : List (Fin 3)}
    (hp : w₁.Perm w₂) (hf : ContDiff ℝ m f) (horder : w₁.length ≤ m) :
    coordinateWordDerivative w₁ f = coordinateWordDerivative w₂ f :=
  ContDiff.orderedDirectionalDerivative_perm (hp.map axis) hf (by simpa using horder)

namespace Test

/-- The same coordinate word acts on the already constructed compact Schwartz core. -/
def coordinateWordDerivative (w : List (Fin 3)) (f : Test) : Test :=
  w.foldr coordinateDerivative f

lemma coordinateWordDerivative_coe (w : List (Fin 3)) (f : Test) :
    ((coordinateWordDerivative w f).val : ℝ³ → ℂ) =
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f.val := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative w f).val x (axis j)) =
      (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f.val) x (axis j))
    rw [ih]

lemma coordinateWordDerivative_ofFn {n : ℕ} (j : Fin n → Fin 3) (f : Test) :
    coordinateWordDerivative (List.ofFn j) f = iteratedCoordinateDerivative j f := by
  induction n with
  | zero =>
    apply Subtype.ext
    ext x
    rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change coordinateDerivative (j 0) (coordinateWordDerivative (List.ofFn (Fin.tail j)) f) = _
    rw [ih (Fin.tail j)]
    apply Subtype.ext
    rfl

/-- This is the cast-free bridge for the canonical replicated multiindex word. -/
lemma coordinateWordDerivative_eq_iterated (w : List (Fin 3)) (f : Test) :
    coordinateWordDerivative w f = iteratedCoordinateDerivative w.get f := by
  simpa only [List.ofFn_get] using coordinateWordDerivative_ofFn w.get f

lemma coordinateWordDerivative_perm {w₁ w₂ : List (Fin 3)} (hp : w₁.Perm w₂)
    (f : Test) : coordinateWordDerivative w₁ f = coordinateWordDerivative w₂ f := by
  apply Subtype.ext
  ext x
  have he := StrongCoupling.Analysis.Sobolev.coordinateWordDerivative_perm hp (f.val.smooth w₁.length) (le_refl _)
  exact (congrFun (coordinateWordDerivative_coe w₁ f) x).trans
    ((congrFun he x).trans (congrFun (coordinateWordDerivative_coe w₂ f) x).symm)

end Test
end StrongCoupling.Analysis.Sobolev
