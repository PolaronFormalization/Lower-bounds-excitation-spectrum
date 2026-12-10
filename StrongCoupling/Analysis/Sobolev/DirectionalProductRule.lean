module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.Test

/-!
# Product rules for iterated directional derivatives
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped ContDiff
namespace StrongCoupling.Analysis.Sobolev

section RealDirections
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : E → F}

/-- Repeated evaluation in one real direction is the ordinary derivative of its affine slice.
The hypothesis is precisely global `Cⁿ`, matching the pinned linear-composition endpoint. -/
lemma iteratedFDeriv_const_direction_eq_iteratedDeriv (hf : ContDiff ℝ n f) (x v : E) :
    iteratedFDeriv ℝ n f x (fun _ => v) =
      iteratedDeriv n (fun t : ℝ => f (x + t • v)) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hs : ContDiff ℝ n (fun y => f (x + y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have he : (fun t : ℝ => f (x + t • v)) = (fun y => f (x + y)) ∘ L := rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, he,
    L.iteratedFDeriv_comp_right hs (0 : ℝ) (le_refl (n : ℕ∞ω))]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    iteratedFDeriv_comp_add_left]

end RealDirections

section Product
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {f g : E → ℂ}

/-- The exact binomial product rule in a fixed real direction, under finite-order
`Cⁿ` regularity; the binomial coefficient is an complex scalar. -/
lemma iteratedFDeriv_const_direction_mul (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (x v : E) :
    iteratedFDeriv ℝ n (fun y => f y * g y) x (fun _ => v) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        iteratedFDeriv ℝ i f x (fun _ => v) *
        iteratedFDeriv ℝ (n - i) g x (fun _ => v) := by
  have hfs : ContDiff ℝ n (fun t : ℝ => f (x + t • v)) :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgs : ContDiff ℝ n (fun t : ℝ => g (x + t • v)) :=
    hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  rw [iteratedFDeriv_const_direction_eq_iteratedDeriv (hf.mul hg) x v]
  have hproduct := iteratedDeriv_mul (hfs.contDiffAt (x := 0)) (hgs.contDiffAt (x := 0))
  change iteratedDeriv n
      ((fun t : ℝ => f (x + t • v)) * (fun t : ℝ => g (x + t • v))) 0 = _
  rw [hproduct]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfi : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hin)
  have hgi : ContDiff ℝ ((n - i : ℕ) : ℕ∞ω) g := hg.of_le (by exact_mod_cast Nat.sub_le n i)
  rw [← iteratedFDeriv_const_direction_eq_iteratedDeriv hfi x v,
    ← iteratedFDeriv_const_direction_eq_iteratedDeriv hgi x v]

end Product
end StrongCoupling.Analysis.Sobolev

end

section

open Finset
open scoped ContDiff

namespace StrongCoupling.Analysis.Sobolev
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A repeated ordinary word is evaluation of the iterated real derivative in that direction. -/
lemma directionWordDerivative_replicate {n : ℕ} {f : E → F}
    (hf : ContDiff ℝ n f) (v : E) :
    ContDiff.orderedDirectionalDerivative (List.replicate n v) f =
      fun x => iteratedFDeriv ℝ n f x (fun _ => v) := by
  induction n generalizing f with
  | zero => funext x; rfl
  | succ n ih =>
    have hfn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    change (fun x => fderiv ℝ (ContDiff.orderedDirectionalDerivative (List.replicate n v) f) x v) = _
    rw [ih hfn]
    funext x
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.contDiffAt (x := x)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
    exact (hd.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin (n + 1) => v)).symm

lemma directionWordDerivative_append (w z : List E) (f : E → F) :
    ContDiff.orderedDirectionalDerivative (w ++ z) f = ContDiff.orderedDirectionalDerivative w (ContDiff.orderedDirectionalDerivative z f) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    change (fun x => fderiv ℝ (ContDiff.orderedDirectionalDerivative (w ++ z) f) x v) = _
    rw [ih]
    rfl
end StrongCoupling.Analysis.Sobolev

namespace StrongCoupling.Analysis.Sobolev

/-- An abbreviation for one constant block in the ordinary coordinate-word operator. -/
abbrev coordinateAxisPower (j : Fin 3) (n : ℕ) (f : ℝ³ → ℂ) :=
  coordinateWordDerivative (List.replicate n j) f

lemma coordinateAxisPower_contDiff {m : ℕ} {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ m f) (j : Fin 3) (n k : ℕ) (h : n + k ≤ m) :
    ContDiff ℝ k (coordinateAxisPower j n f) :=
  coordinateWordDerivative_contDiff hf _ _ (by simpa using h)

lemma coordinateAxisPower_eq_iteratedFDeriv {n : ℕ} {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ n f) (j : Fin 3) :
    coordinateAxisPower j n f = fun x => iteratedFDeriv ℝ n f x (fun _ => axis j) := by
  simpa only [coordinateAxisPower, coordinateWordDerivative, List.map_replicate] using
    directionWordDerivative_replicate hf (axis j)

lemma coordinateAxisPower_eq_slice {n : ℕ} {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ n f) (j : Fin 3) (x : ℝ³) :
    coordinateAxisPower j n f x =
      iteratedDeriv n (fun t : ℝ => f (x + t • axis j)) 0 := by
  rw [coordinateAxisPower_eq_iteratedFDeriv hf]
  exact iteratedFDeriv_const_direction_eq_iteratedDeriv hf _ _

lemma coordinateAxisPower_mul (j : Fin 3) (n : ℕ)
    {f g : ℝ³ → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    coordinateAxisPower j n (fun y => f y * g y) = fun x =>
      ∑ i ∈ range (n + 1), (n.choose i : ℂ) *
        (coordinateAxisPower j i f x * coordinateAxisPower j (n - i) g x) := by
  funext x
  rw [coordinateAxisPower_eq_iteratedFDeriv (hf.mul hg)]
  dsimp only
  rw [iteratedFDeriv_const_direction_mul hf hg x (axis j)]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hfi : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hin)
  have hgi : ContDiff ℝ ((n - i : ℕ) : ℕ∞ω) g :=
    hg.of_le (by exact_mod_cast Nat.sub_le n i)
  rw [coordinateAxisPower_eq_iteratedFDeriv hfi, coordinateAxisPower_eq_iteratedFDeriv hgi]
  ring

lemma coordinateAxisPower_const_mul (j : Fin 3) (n : ℕ) (c : ℂ)
    {f : ℝ³ → ℂ} (hf : ContDiff ℝ n f) :
    coordinateAxisPower j n (fun x => c * f x) = fun x => c * coordinateAxisPower j n f x := by
  funext x
  rw [coordinateAxisPower_eq_slice (contDiff_const.mul hf), coordinateAxisPower_eq_slice hf]
  exact iteratedDeriv_const_mul_field _ _

lemma coordinateAxisPower_sum {ι : Type*} (j : Fin 3) (n : ℕ) (s : Finset ι)
    (f : ι → ℝ³ → ℂ) (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    coordinateAxisPower j n (fun x => ∑ i ∈ s, f i x) =
      fun x => ∑ i ∈ s, coordinateAxisPower j n (f i) x := by
  classical
  funext x
  rw [coordinateAxisPower_eq_slice (ContDiff.sum hf)]
  have hslices : ∀ i ∈ s,
      ContDiffAt ℝ n (fun t : ℝ => f i (x + t • axis j)) 0 := by
    intro i hi
    exact ((hf i hi).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
  rw [iteratedDeriv_fun_sum (f := fun i t => f i (x + t • axis j))
    (I := s) hslices]
  apply Finset.sum_congr rfl
  intro i hi
  exact (coordinateAxisPower_eq_slice (hf i hi) j x).symm

/-- Two successive blocks of derivatives: the bounded binomial box is literal. -/
lemma coordinateAxisPower_two_mul (j l : Fin 3) (a b : ℕ)
    {f g : ℝ³ → ℂ}
    (hf : ContDiff ℝ (a + b : ℕ) f) (hg : ContDiff ℝ (a + b : ℕ) g)
    (x : ℝ³) :
    coordinateAxisPower j a (coordinateAxisPower l b (fun y => f y * g y)) x =
      ∑ i ∈ range (a + 1), ∑ k ∈ range (b + 1),
        ((a.choose i : ℂ) * (b.choose k : ℂ)) *
          (coordinateAxisPower j i (coordinateAxisPower l k f) x *
            coordinateAxisPower j (a - i) (coordinateAxisPower l (b - k) g) x) := by
  have hfb : ContDiff ℝ b f := hf.of_le (by exact_mod_cast (by omega : b ≤ a + b))
  have hgb : ContDiff ℝ b g := hg.of_le (by exact_mod_cast (by omega : b ≤ a + b))
  have hfk (k : ℕ) (hk : k ∈ range (b + 1)) :
      ContDiff ℝ a (coordinateAxisPower l k f) :=
    coordinateAxisPower_contDiff hf l k a (by have := mem_range.mp hk; omega)
  have hgk (k : ℕ) (hk : k ∈ range (b + 1)) :
      ContDiff ℝ a (coordinateAxisPower l (b - k) g) :=
    coordinateAxisPower_contDiff hg l (b - k) a (by omega)
  let term (k : ℕ) (y : ℝ³) :=
    (b.choose k : ℂ) * (coordinateAxisPower l k f y * coordinateAxisPower l (b - k) g y)
  have hterm (k : ℕ) (hk : k ∈ range (b + 1)) : ContDiff ℝ a (term k) :=
    contDiff_const.mul ((hfk k hk).mul (hgk k hk))
  rw [coordinateAxisPower_mul l b hfb hgb]
  change coordinateAxisPower j a (fun y => ∑ k ∈ range (b + 1), term k y) x = _
  rw [coordinateAxisPower_sum j a (range (b + 1)) term hterm]
  have he (k : ℕ) (hk : k ∈ range (b + 1)) :
      coordinateAxisPower j a (term k) x =
        ∑ i ∈ range (a + 1), ((a.choose i : ℂ) * (b.choose k : ℂ)) *
          (coordinateAxisPower j i (coordinateAxisPower l k f) x *
            coordinateAxisPower j (a - i) (coordinateAxisPower l (b - k) g) x) := by
    dsimp only [term]
    rw [coordinateAxisPower_const_mul j a _ ((hfk k hk).mul (hgk k hk)),
      coordinateAxisPower_mul j a (hfk k hk) (hgk k hk)]
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    (∑ k ∈ range (b + 1), coordinateAxisPower j a (term k) x) =
        ∑ k ∈ range (b + 1), ∑ i ∈ range (a + 1),
          ((a.choose i : ℂ) * (b.choose k : ℂ)) *
            (coordinateAxisPower j i (coordinateAxisPower l k f) x *
              coordinateAxisPower j (a - i) (coordinateAxisPower l (b - k) g) x) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact he k hk
    _ = _ := Finset.sum_comm

/-- The canonical three-block word from the source, on ordinary functions. -/
abbrev coordinateBlockDerivative (a b c : ℕ) (f : ℝ³ → ℂ) :=
  coordinateWordDerivative (List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2) f

lemma coordinateBlockDerivative_eq (a b c : ℕ) (f : ℝ³ → ℂ) :
    coordinateBlockDerivative a b c f =
      coordinateAxisPower 0 a (coordinateAxisPower 1 b (coordinateAxisPower 2 c f)) := by
  simp only [coordinateBlockDerivative, coordinateAxisPower, coordinateWordDerivative,
    List.map_append, directionWordDerivative_append]

/-- Full three-axis Leibniz formula in the exact bounded multiindex box. Only `C^(a+b+c)`
is assumed; no derivative permutation or analyticity is used in this product expansion. -/
theorem coordinateBlockDerivative_mul (a b c : ℕ)
    {f g : ℝ³ → ℂ}
    (hf : ContDiff ℝ (a + b + c : ℕ) f) (hg : ContDiff ℝ (a + b + c : ℕ) g)
    (x : ℝ³) :
    coordinateBlockDerivative a b c (fun y => f y * g y) x =
      ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1),
        ((a.choose i : ℂ) * (b.choose j : ℂ) * (c.choose k : ℂ)) *
          (coordinateBlockDerivative i j k f x *
            coordinateBlockDerivative (a - i) (b - j) (c - k) g x) := by
  have hfbc : ContDiff ℝ (b + c : ℕ) f := hf.of_le (by exact_mod_cast (by omega : b + c ≤ a + b + c))
  have hgbc : ContDiff ℝ (b + c : ℕ) g := hg.of_le (by exact_mod_cast (by omega : b + c ≤ a + b + c))
  let F (j k : ℕ) := coordinateAxisPower 1 j (coordinateAxisPower 2 k f)
  let G (j k : ℕ) := coordinateAxisPower 1 (b - j) (coordinateAxisPower 2 (c - k) g)
  have hF (j k : ℕ) (hj : j ∈ range (b + 1)) (hk : k ∈ range (c + 1)) :
      ContDiff ℝ a (F j k) := by
    have ht : ContDiff ℝ (a + b : ℕ) (coordinateAxisPower 2 k f) :=
      coordinateAxisPower_contDiff hf 2 k (a + b) (by have := mem_range.mp hk; omega)
    exact coordinateAxisPower_contDiff ht 1 j a (by have := mem_range.mp hj; omega)
  have hG (j k : ℕ) (_hj : j ∈ range (b + 1)) (_hk : k ∈ range (c + 1)) :
      ContDiff ℝ a (G j k) := by
    have ht : ContDiff ℝ (a + b : ℕ) (coordinateAxisPower 2 (c - k) g) :=
      coordinateAxisPower_contDiff hg 2 (c - k) (a + b) (by omega)
    exact coordinateAxisPower_contDiff ht 1 (b - j) a (by omega)
  let term (j k : ℕ) (y : ℝ³) :=
    ((b.choose j : ℂ) * (c.choose k : ℂ)) * (F j k y * G j k y)
  have hterm (j k : ℕ) (hj : j ∈ range (b + 1)) (hk : k ∈ range (c + 1)) :
      ContDiff ℝ a (term j k) :=
    contDiff_const.mul ((hF j k hj hk).mul (hG j k hj hk))
  let out (i j k : ℕ) :=
    ((a.choose i : ℂ) * (b.choose j : ℂ) * (c.choose k : ℂ)) *
      (coordinateAxisPower 0 i (F j k) x * coordinateAxisPower 0 (a - i) (G j k) x)
  have hinner : coordinateAxisPower 1 b (coordinateAxisPower 2 c (fun y => f y * g y)) =
      fun y => ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1), term j k y := by
    funext y
    exact coordinateAxisPower_two_mul 1 2 b c hfbc hgbc y
  have hsum (j : ℕ) (hj : j ∈ range (b + 1)) :
      ContDiff ℝ a (fun y => ∑ k ∈ range (c + 1), term j k y) :=
    ContDiff.sum (fun k hk => hterm j k hj hk)
  have hexpand (j : ℕ) (hj : j ∈ range (b + 1)) :
      coordinateAxisPower 0 a (fun y => ∑ k ∈ range (c + 1), term j k y) x =
        ∑ k ∈ range (c + 1), ∑ i ∈ range (a + 1), out i j k := by
    rw [coordinateAxisPower_sum 0 a (range (c + 1)) (term j) (fun k hk => hterm j k hj hk)]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [term]
    rw [coordinateAxisPower_const_mul 0 a _ ((hF j k hj hk).mul (hG j k hj hk)),
      coordinateAxisPower_mul 0 a (hF j k hj hk) (hG j k hj hk)]
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [out]
    ring
  simp only [coordinateBlockDerivative_eq]
  rw [hinner, coordinateAxisPower_sum 0 a (range (b + 1))
    (fun j y => ∑ k ∈ range (c + 1), term j k y) hsum]
  change (∑ j ∈ range (b + 1),
    coordinateAxisPower 0 a (fun y => ∑ k ∈ range (c + 1), term j k y) x) =
      ∑ i ∈ range (a + 1), ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1), out i j k
  calc
    _ = ∑ j ∈ range (b + 1), ∑ k ∈ range (c + 1), ∑ i ∈ range (a + 1), out i j k := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hexpand j hj
    _ = ∑ j ∈ range (b + 1), ∑ i ∈ range (a + 1), ∑ k ∈ range (c + 1), out i j k := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

end StrongCoupling.Analysis.Sobolev

end

section

open Finset
open scoped ContDiff
namespace StrongCoupling.Analysis.Sobolev

lemma coordinateWord_count_sum (w : List (Fin 3)) :
    w.count 0 + w.count 1 + w.count 2 = w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    fin_cases j <;> simp <;> omega

lemma coordinateWordDerivative_eq_block {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) :
    coordinateWordDerivative w f =
      coordinateBlockDerivative (w.count 0) (w.count 1) (w.count 2) f := by
  have hp : w.Perm (List.replicate (w.count 0) 0 ++
      List.replicate (w.count 1) 1 ++ List.replicate (w.count 2) 2) := by
    apply List.perm_iff_count.mpr
    intro j
    fin_cases j <;> simp [List.count_replicate]
  exact coordinateWordDerivative_perm hp (hf.of_le (by simp)) le_rfl

/-- Finite Leibniz preserves the exponent when one factor has bounded
admitted derivatives and the other has exponentially bounded derivatives. -/
theorem exists_coordinateWord_product_exponential_bound
    (f g : ℝ³ → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖coordinateWordDerivative w f x‖ ≤ B)
    (a : ℝ) (n : ℕ)
    (hgb : ∀ w : List (Fin 3), w.length ≤ n → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖coordinateWordDerivative w g x‖ ≤ B * Real.exp (-a * ‖x‖))
    (w : List (Fin 3)) (hw : w.length ≤ n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w (fun y => f y * g y) x‖ ≤ B * Real.exp (-a * ‖x‖) := by
  let p := w.count 0
  let q := w.count 1
  let r := w.count 2
  have horder : p + q + r ≤ n := (coordinateWord_count_sum w).trans_le hw
  choose A hA hAb using hfb
  have hrem (i j k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateBlockDerivative (p - i) (q - j) (r - k) g x‖ ≤ B * Real.exp (-a * ‖x‖) := by
    apply hgb
    simp only [List.length_append, List.length_replicate]
    omega
  choose B hB hBb using hrem
  let v : ℕ → ℕ → ℕ → List (Fin 3) :=
    fun i j k => List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2
  let c := fun i j k => (p.choose i : ℂ) * (q.choose j : ℂ) * (r.choose k : ℂ)
  let D := ∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
    ‖c i j k‖ * A (v i j k) * B i j k
  have hD : 0 ≤ D := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro k _
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (hA _)) (hB i j k)
  refine ⟨D, hD, ?_⟩
  intro x
  rw [coordinateWordDerivative_eq_block (hf.mul hg) w]
  change ‖coordinateBlockDerivative p q r (fun y => f y * g y) x‖ ≤ D * Real.exp (-a * ‖x‖)
  rw [coordinateBlockDerivative_mul p q r (hf.of_le (by simp)) (hg.of_le (by simp))]
  change ‖∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
      c i j k * (coordinateBlockDerivative i j k f x *
        coordinateBlockDerivative (p - i) (q - j) (r - k) g x)‖ ≤
    (∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1), ∑ k ∈ range (r + 1),
      ‖c i j k‖ * A (v i j k) * B i j k) * Real.exp (-a * ‖x‖)
  simp_rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ ?_
  intro i _
  refine norm_sum_le_of_le _ ?_
  intro j _
  refine norm_sum_le_of_le _ ?_
  intro k _
  rw [norm_mul, norm_mul]
  have hfa : ‖coordinateBlockDerivative i j k f x‖ ≤ A (v i j k) := hAb (v i j k) x
  have hmul := mul_le_mul hfa (hBb i j k x)
    (norm_nonneg (coordinateBlockDerivative (p - i) (q - j) (r - k) g x)) (hA _)
  have hcalc : ‖c i j k‖ *
      (‖coordinateBlockDerivative i j k f x‖ *
        ‖coordinateBlockDerivative (p - i) (q - j) (r - k) g x‖) ≤
      ‖c i j k‖ * A (v i j k) * B i j k * Real.exp (-a * ‖x‖) :=
    (mul_le_mul_of_nonneg_left hmul (norm_nonneg (c i j k))).trans_eq (by ring)
  simpa only [c, norm_mul, mul_assoc] using hcalc

end StrongCoupling.Analysis.Sobolev

end
