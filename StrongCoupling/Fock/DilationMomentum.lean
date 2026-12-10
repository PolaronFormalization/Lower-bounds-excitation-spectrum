module

public import StrongCoupling.Fock.Dilation
public import MathPhys.QFT.Fock.SecondQuantization

/-!
# The maximal momentum graph under Fock dilation

If `v = P_f,j u`, then `P_f,j D_a u = a⁻¹ D_a v`. This statement on
the entire graph also gives invariance of the exact domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

theorem sectorMomentum_dilate (a : ℝ) (n : ℕ) (k : Configuration n) :
    sectorMomentum n (a • k) = a • sectorMomentum n k := by
  simp only [sectorMomentum, Pi.smul_apply, Finset.smul_sum]

theorem dilation_momentum_graph (a : ℝ) (ha : 0 < a) (j : Fin 3) {u v : Space}
    (hu : (u, v) ∈ (momentum j).graph) :
    (dilation a ha u, ((a⁻¹ : ℝ) : ℂ) • dilation a ha v) ∈ (momentum j).graph := by
  rw [momentum_graph_iff] at hu ⊢
  intro n
  simp only [lp.coeFn_smul, Pi.smul_apply, dilation_apply, map_smul]
  filter_upwards [sectorDilation_ae a ha n (u n), sectorDilation_ae a ha n (v n),
    (dilation_quasiMeasurePreserving ha n).ae (hu n),
    Lp.coeFn_smul ((a⁻¹ : ℝ) : ℂ) (sectorEmbedding n (sectorDilation a ha n (v n)))]
    with k hx hy hm hs
  rw [hs, Pi.smul_apply, hy, ← hm, hx, sectorMomentum_dilate, PiLp.smul_apply]
  simp only [smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_mul]
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp

theorem dilation_mem_momentum (a : ℝ) (ha : 0 < a) (j : Fin 3) {u : Space}
    (hu : u ∈ (momentum j).domain) :
    dilation a ha u ∈ (momentum j).domain :=
  (momentum j).mem_domain_of_mem_graph
    (dilation_momentum_graph a ha j ((momentum j).mem_graph ⟨u, hu⟩))

theorem dilation_mem_momentum_iff (a : ℝ) (ha : 0 < a) (j : Fin 3) (u : Space) :
    dilation a ha u ∈ (momentum j).domain ↔ u ∈ (momentum j).domain := by
  refine ⟨fun h => ?_, dilation_mem_momentum a ha j⟩
  have h' := dilation_mem_momentum a⁻¹ (inv_pos.mpr ha) j h
  rwa [← dilation_symm, LinearIsometryEquiv.symm_apply_apply] at h'

end Fock
