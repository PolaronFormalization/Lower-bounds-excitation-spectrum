module

public import MathPhys.QFT.Fock.TensorDensity
public import MathPhys.QFT.Fock.TensorPolarization
public import MathPhys.Analysis.Series.Coefficient
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Totality of exponential vectors

Exponential vectors over any dense one-particle subspace span a dense
subspace of Fock space. The same argument applies to any nowhere-zero
sector weights for which the weighted exponential vectors exist in Fock
space, providing graph cores for number powers without assuming them.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace Fock

private theorem scalar_inner_one_zero (z : ℂ) (h : ⟪z,(1 : ℂ)⟫_ℂ = 0) : z = 0 := by
  rw [RCLike.inner_apply,one_mul] at h
  exact star_eq_zero.mp h

section Weighted

variable (w : ℕ → ℂ) (E : OneParticleSpace → Space)
  (hE : ∀ g n, E g n = w n • exponentialSector g n)

include hE

theorem weightedExponential_smul (g : OneParticleSpace) (t : ℝ) (n : ℕ) :
    E (t • g) n = (t : ℂ)^n • E g n := by
  rw [hE,hE]
  unfold exponentialSector
  have hs : t • g = (t : ℂ) • g := (IsScalarTower.algebraMap_smul ℂ t g).symm
  rw [hs,tensorPower_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem weightedExponential_orthogonal_coefficient
    (D : Submodule ℂ OneParticleSpace) (u : Space)
    (hu : ∀ g ∈ D, ⟪u,E g⟫_ℂ = 0) (g : OneParticleSpace) (hg : g ∈ D) (n : ℕ) :
    ⟪u n,E g n⟫_ℂ = 0 := by
  have hs : Summable (fun n => ‖⟪u n,E g n⟫_ℂ‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_inner_le_norm (𝕜 := ℂ) _ _) (lp.summable_mul ?_ u (E g))
    rw [Real.holderConjugate_iff]
    norm_num
  apply MathPhys.Series.unique (fun j => ⟪u j,E g j⟫_ℂ) hs _ n
  intro t _
  have h := hu (t • g) (D.smul_mem (t : ℂ) hg)
  rw [lp.inner_eq_tsum] at h
  convert h using 1
  apply tsum_congr
  intro j
  rw [weightedExponential_smul w E hE,inner_smul_right]
  ring

theorem weightedExponential_orthogonal_tensor (hw : ∀ n, w n ≠ 0)
    (D : Submodule ℂ OneParticleSpace) (u : Space)
    (hu : ∀ g ∈ D, ⟪u,E g⟫_ℂ = 0) (g : OneParticleSpace) (hg : g ∈ D) (n : ℕ) :
    ⟪u n,tensorPower n g⟫_ℂ = 0 := by
  have h := weightedExponential_orthogonal_coefficient w E hE D u hu g hg n
  rw [hE,exponentialSector,inner_smul_right,inner_smul_right] at h
  have hc : (↑((Real.sqrt (n.factorial : ℝ))⁻¹) : ℂ) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < (n.factorial : ℝ)))))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hw n))).resolve_left hc

theorem weightedExponential_orthogonal_product (hw : ∀ n, w n ≠ 0)
    (D : Submodule ℂ OneParticleSpace) (u : Space)
    (hu : ∀ g ∈ D, ⟪u,E g⟫_ℂ = 0) (n : ℕ) (g : Fin n → D) :
    ⟪u n,symmetricTensor n (fun i => (g i : OneParticleSpace))⟫_ℂ = 0 := by
  let L := innerSL ℂ (u n)
  have hsum : L (∑ δ : Fin n → Bool, (∏ j, polarizationSign (δ j)) •
      symmetricTensor n (fun _ => ∑ j, polarizationSign (δ j) • (g j : OneParticleSpace))) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro δ _
    rw [map_smul,symmetricTensor_diagonal]
    have hg : (∑ j, polarizationSign (δ j) • (g j : OneParticleSpace)) ∈ D :=
      D.sum_mem (fun j _ => D.smul_mem _ (g j).property)
    change (∏ j, polarizationSign (δ j)) • ⟪u n,tensorPower n _⟫_ℂ = 0
    rw [weightedExponential_orthogonal_tensor w E hE hw D u hu _ hg n,smul_zero]
  rw [symmetricTensor_polarization,map_smul] at hsum
  have hn : ((2 : ℂ)^n * (n.factorial : ℂ)) ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    exact_mod_cast Nat.factorial_ne_zero n
  exact (smul_eq_zero.mp hsum).resolve_left hn

theorem weightedExponential_orthogonal_zero (hw : ∀ n, w n ≠ 0)
    (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) (u : Space)
    (hu : ∀ g ∈ D, ⟪u,E g⟫_ℂ = 0) : u = 0 := by
  apply lp.ext
  funext n
  have hn : u n = 0 := by
    cases n with
    | zero =>
      have h := weightedExponential_orthogonal_tensor w E hE hw D u hu 0 D.zero_mem 0
      change ⟪u 0,(1 : ℂ)⟫_ℂ = 0 at h
      exact scalar_inner_one_zero (u 0) h
    | succ n =>
      let L := innerSL ℂ (u (n+1))
      have hk : LinearMap.ker L.toLinearMap = ⊤ := by
        apply symmetricTensor_dense_subspace_criterion n D hD _ L.isClosed_ker
        intro g
        exact weightedExponential_orthogonal_product w E hE hw D u hu (n+1) g
      have hs : L (u (n+1)) = 0 :=
        show u (n+1) ∈ LinearMap.ker L.toLinearMap from hk ▸ Submodule.mem_top
      exact inner_self_eq_zero.mp hs
  exact hn

/-- Any existing, nowhere-zero sector weighting of exponential vectors is total. -/
theorem weightedExponential_dense (hw : ∀ n, w n ≠ 0)
    (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) :
    Dense (Submodule.span ℂ (Set.range (fun g : D => E g)) : Set Space) := by
  let V := Submodule.span ℂ (Set.range (fun g : D => E g))
  change Dense (V : Set Space)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_eq_bot_iff,Submodule.orthogonal_closure]
  apply le_antisymm _ bot_le
  intro u hu
  rw [Submodule.mem_bot]
  apply weightedExponential_orthogonal_zero w E hE hw D hD u
  intro g hg
  exact (V.mem_orthogonal' u).mp hu (E g)
    (Submodule.subset_span (Set.mem_range_self (⟨g,hg⟩ : D)))

end Weighted

/-- Algebraic span of the exponential vectors over a one-particle subspace. -/
def exponentialSpan (D : Submodule ℂ OneParticleSpace) : Submodule ℂ Space :=
  Submodule.span ℂ {u | ∃ g ∈ D, u = exponential g}

/-- Exponential vectors over every dense one-particle subspace are total. -/
theorem exponentialSpan_dense (D : Submodule ℂ OneParticleSpace)
    (hD : Dense (D : Set OneParticleSpace)) : Dense (exponentialSpan D : Set Space) := by
  have h := weightedExponential_dense (fun _ => 1) exponential
    (fun g n => by simp [exponential_apply]) (fun _ => one_ne_zero) D hD
  have hs : {u : Space | ∃ g ∈ D, u = exponential g} =
      Set.range (fun g : D => exponential g) := by
    ext u
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨g,hg⟩,rfl⟩
    · rintro ⟨⟨g,hg⟩,rfl⟩
      exact ⟨g,hg,rfl⟩
  change Dense (Submodule.span ℂ {u : Space | ∃ g ∈ D, u = exponential g} : Set Space)
  rw [hs]
  exact h

end Fock
