module

public import MathPhys.QFT.Fock.ExponentialNumber
public import MathPhys.QFT.Fock.ExponentialTotality
public import MathPhys.QFT.Fock.NumberDomains
public import MathPhys.Analysis.Operators.DiagonalGraph

/-!
# Exponential cores for number powers

Exponential vectors over any dense one-particle subspace form a graph
core for every nonnegative number power. The proof uses genuine weighted
exponential vectors, their totality, and bounded diagonal graph
coordinates. The result gives simultaneous approximation of a vector
and its number-power image, rather than only ambient norm density.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace Fock

theorem exponentialSpan_le_numberPower (r : ℝ) (hr : 0 ≤ r)
    (D : Submodule ℂ OneParticleSpace) : exponentialSpan D ≤ (numberPower r).domain := by
  apply Submodule.span_le.mpr
  rintro u ⟨g, _, rfl⟩
  exact exponential_mem_numberPower r hr g

theorem exponentialSpan_le_shiftedNumberPower (r : ℝ) (hr : 0 ≤ r)
    (D : Submodule ℂ OneParticleSpace) : exponentialSpan D ≤ (shiftedNumberPower r).domain := by
  apply Submodule.span_le.mpr
  rintro u ⟨g, _, rfl⟩
  exact exponential_mem_shiftedNumberPower r hr g

theorem weightedExponential_span_dense (r : ℝ) (hr : 0 ≤ r)
    (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) :
    Dense (Submodule.span ℂ (Set.range (fun g : D => weightedExponential r hr g)) : Set Space) := by
  apply weightedExponential_dense (fun n => ((((n : ℝ) + 1) ^ r : ℝ) : ℂ))
    (weightedExponential r hr) (weightedExponential_apply r hr) _ D hD
  intro n
  exact_mod_cast (Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ) + 1) r).ne'

theorem weightedExponential_reciprocal (r : ℝ) (hr : 0 ≤ r) (g : OneParticleSpace) :
    lp.reciprocalDiagonal Sector (fun n => ((n : ℝ) + 1) ^ r)
      (fun n => Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr)
      (weightedExponential r hr g) = exponential g :=
  lp.reciprocalDiagonal_diagonal Sector _ _ _

/-- A polynomially dominated diagonal has an exponential core when its domain controls the weight. -/
theorem diagonal_exponential_graph_closure (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ n, |a n| ≤ ((n : ℝ) + 1) ^ r)
    (hdom : (lp.diagonal Sector a).domain ≤ (shiftedNumberPower r).domain)
    (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) :
    closure (((lp.diagonal Sector a).domRestrict (exponentialSpan D)).graph : Set (Space × Space)) =
      ((lp.diagonal Sector a).graph : Set (Space × Space)) := by
  let hb : ∀ n : ℕ, 1 ≤ ((n : ℝ) + 1) ^ r :=
    fun n => Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr
  apply lp.diagonal_graph_closure_of_dense Sector a (fun n => ((n : ℝ) + 1) ^ r) hb ha hdom
    (exponentialSpan D) (Submodule.span ℂ (Set.range (fun g : D => weightedExponential r hr g)))
    (weightedExponential_span_dense r hr D hD)
  have hle : Submodule.span ℂ (Set.range (fun g : D => weightedExponential r hr g)) ≤
      (exponentialSpan D).comap (lp.reciprocalDiagonal Sector _ hb).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro u ⟨g, rfl⟩
    change lp.reciprocalDiagonal Sector _ hb (weightedExponential r hr g) ∈ exponentialSpan D
    rw [weightedExponential_reciprocal]
    exact Submodule.subset_span ⟨g, g.property, rfl⟩
  exact fun v hv => hle hv

theorem shiftedNumberPower_exponential_graph_closure (r : ℝ) (hr : 0 ≤ r)
    (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) :
    closure (((shiftedNumberPower r).domRestrict (exponentialSpan D)).graph : Set (Space × Space)) =
      ((shiftedNumberPower r).graph : Set (Space × Space)) :=
  diagonal_exponential_graph_closure _ r hr
    (fun n => le_of_eq (abs_of_nonneg (Real.rpow_nonneg (by positivity) _))) le_rfl D hD

theorem numberPower_exponential_graph_closure (r : ℝ) (hr : 0 ≤ r)
    (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) :
    closure (((numberPower r).domRestrict (exponentialSpan D)).graph : Set (Space × Space)) =
      ((numberPower r).graph : Set (Space × Space)) := by
  apply diagonal_exponential_graph_closure _ r hr _ (numberPower_domain_le_shifted r hr) D hD
  intro n
  rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ n + 1) hr

theorem number_exponential_graph_closure (D : Submodule ℂ OneParticleSpace)
    (hD : Dense (D : Set OneParticleSpace)) :
    closure ((number.domRestrict (exponentialSpan D)).graph : Set (Space × Space)) =
      (number.graph : Set (Space × Space)) := by
  simpa only [numberPower_one] using numberPower_exponential_graph_closure 1 zero_le_one D hD

theorem numberRoot_exponential_graph_closure (D : Submodule ℂ OneParticleSpace)
    (hD : Dense (D : Set OneParticleSpace)) :
    closure (((numberPower (1 / 2)).domRestrict (exponentialSpan D)).graph : Set (Space × Space)) =
      ((numberPower (1 / 2)).graph : Set (Space × Space)) :=
  numberPower_exponential_graph_closure (1 / 2) (by norm_num) D hD

end Fock
