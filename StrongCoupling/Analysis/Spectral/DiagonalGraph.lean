module

public import MathPhys.Analysis.Operators.Unitary
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# A self-adjoint operator with a complete family of eigenvectors

Symmetry identifies every coordinate of the image. Conversely, a pair satisfying
the coordinate equations is a limit of finite sums of eigenvector graph pairs.
Closedness then yields the maximal graph, including for unbounded eigenvalues.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped ENNReal

namespace StrongCoupling.Analysis.Spectral

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Eigenvalues on a Hilbert basis determine the full graph of a self-adjoint operator. -/
theorem selfAdjoint_graph_iff_basis (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (b : HilbertBasis I ℂ H) (w : I → ℝ)
    (he : ∀ i, (b i, (w i : ℂ) • b i) ∈ A.graph) (x y : H) :
    (x, y) ∈ A.graph ↔ ∀ i, b.repr y i = (w i : ℂ) * b.repr x i := by
  constructor
  · intro hxy i
    obtain ⟨u, hu, hv⟩ := A.mem_graph_iff.mp (he i)
    have hp := A.adjoint_graph_iff hA.dense_domain (x, y)
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at hp
    have h := hp.mp hxy u
    rw [hv, hu, inner_smul_left, Complex.conj_ofReal] at h
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    exact h.symm
  · intro hxy
    have hc : IsClosed (A.graph : Set (H × H)) := hA.isClosed
    apply hc.mem_of_tendsto ((b.hasSum_repr x).prodMk (b.hasSum_repr y))
    filter_upwards with s
    apply A.graph.sum_mem
    intro i _
    rw [hxy i, mul_comm, mul_smul]
    exact A.graph.smul_mem (b.repr x i) (he i)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Pull the graph back along a unitary that sends the reference basis to eigenvectors. -/
theorem selfAdjoint_graph_iff_unitary_basis (A : K →ₗ.[ℂ] K) (hA : IsSelfAdjoint A)
    (b : HilbertBasis I ℂ H) (w : I → ℝ) (U : H ≃ₗᵢ[ℂ] K)
    (he : ∀ i, (U (b i), (w i : ℂ) • U (b i)) ∈ A.graph) (x y : K) :
    (x, y) ∈ A.graph ↔
      ∀ i, b.repr (U.symm y) i = (w i : ℂ) * b.repr (U.symm x) i := by
  have he' (i : I) : (b i, (w i : ℂ) • b i) ∈ (A.unitaryConj U.symm).graph := by
    simpa only [LinearPMap.unitaryConj_graph_iff, LinearIsometryEquiv.symm_symm, map_smul] using he i
  simpa only [LinearPMap.unitaryConj_graph_iff, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply] using
    selfAdjoint_graph_iff_basis (A.unitaryConj U.symm) (A.unitaryConj_isSelfAdjoint U.symm hA)
      b w he' (U.symm x) (U.symm y)

omit [CompleteSpace K] in
private theorem diagonal_domain_of_graph (A : K →ₗ.[ℂ] K)
    (B : K ≃ₗᵢ[ℂ] lp (fun _ : I => ℂ) 2) (w : I → ℝ) (x : K)
    (hg : ∀ y, (x, y) ∈ A.graph ↔ ∀ i, B y i = (w i : ℂ) * B x i) :
    x ∈ A.domain ↔ Summable (fun i => w i ^ 2 * ‖B x i‖ ^ 2) := by
  let z := fun i => (w i : ℂ) * B x i
  have hz : Memℓp z 2 ↔ Summable (fun i => w i ^ 2 * ‖B x i‖ ^ 2) := by
    rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
    simp only [z, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [LinearPMap.mem_domain_iff, ← hz]
  constructor
  · rintro ⟨y, hy⟩
    have he : ⇑(B y) = z := funext ((hg y).mp hy)
    rw [← he]
    exact (B y).property
  · intro h
    refine ⟨B.symm ⟨z, h⟩, (hg _).mpr ?_⟩
    rw [B.apply_symm_apply]
    exact fun _ => rfl

/-- The diagonal operator domain consists of the vectors with a finite second
spectral moment, including when the sequence of eigenvalues is unbounded. -/
theorem selfAdjoint_domain_iff_basis (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (b : HilbertBasis I ℂ H) (w : I → ℝ)
    (he : ∀ i, (b i, (w i : ℂ) • b i) ∈ A.graph) (x : H) :
    x ∈ A.domain ↔ Summable (fun i => w i ^ 2 * ‖b.repr x i‖ ^ 2) :=
  diagonal_domain_of_graph A b.repr w x (selfAdjoint_graph_iff_basis A hA b w he x)

/-- The same criterion in coordinates transported by a diagonalizing unitary. -/
theorem selfAdjoint_domain_iff_unitary_basis (A : K →ₗ.[ℂ] K) (hA : IsSelfAdjoint A)
    (b : HilbertBasis I ℂ H) (w : I → ℝ) (U : H ≃ₗᵢ[ℂ] K)
    (he : ∀ i, (U (b i), (w i : ℂ) • U (b i)) ∈ A.graph) (x : K) :
    x ∈ A.domain ↔ Summable (fun i => w i ^ 2 * ‖b.repr (U.symm x) i‖ ^ 2) :=
  diagonal_domain_of_graph A (U.symm.trans b.repr) w x
    (selfAdjoint_graph_iff_unitary_basis A hA b w U he x)

end StrongCoupling.Analysis.Spectral
