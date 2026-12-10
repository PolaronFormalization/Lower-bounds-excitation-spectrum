module

public import MathPhys.QFT.Fock.Weyl
public import MathPhys.Analysis.Measure.UnitaryFamily

/-!
# Strong continuity of Weyl displacement

The exponential-vector formula is continuous in the displacement.
Density and the common isometry bound extend continuity to every Fock
vector. The resulting joint action is continuous; no operator-norm
continuity is asserted.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

theorem Weyl.shiftedExponential_continuous (g : OneParticleSpace) : Continuous (fun f => Weyl.shiftedExponential f g) := by
  unfold Weyl.shiftedExponential
  have hc : Continuous (fun f => Weyl.coefficient f g) := by
    unfold Weyl.coefficient
    fun_prop
  have hg : Continuous (fun f : OneParticleSpace => g+f) := continuous_const.fun_add continuous_id
  have he : Continuous (fun f : OneParticleSpace => exponential (g+f)) := exponential_continuous.comp hg
  exact hc.fun_smul he

theorem Weyl.isometry_continuous_span (u : Space) (hu : u ∈ exponentialSpan ⊤) :
    Continuous (fun f => Weyl.isometry f u) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, _, rfl⟩ := hx
    simpa only [Weyl.isometry_exponential] using Weyl.shiftedExponential_continuous g
  | zero =>
    simp only [map_zero]
    exact continuous_const
  | add x y hx hy ihx ihy =>
    simpa only [map_add] using ihx.fun_add ihy
  | smul a x hx ih =>
    simpa only [map_smul] using ih.fun_const_smul a

theorem Weyl.isometry_strong_continuous (u : Space) : Continuous (fun f => Weyl.isometry f u) := by
  apply continuous_iff_continuousAt.mpr
  intro f₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨v, hv, huv⟩ := (exponentialSpan_dense ⊤ (by simp)).exists_dist_lt u
    (by linarith : 0 < ε/4)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (Weyl.isometry_continuous_span v hv).continuousAt
    (ε/2) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro f hf
  have hmid := hd hf
  have h₁ := dist_triangle (Weyl.isometry f u) (Weyl.isometry f v) (Weyl.isometry f₀ u)
  have h₂ := dist_triangle (Weyl.isometry f v) (Weyl.isometry f₀ v) (Weyl.isometry f₀ u)
  rw [(Weyl.isometry f).isometry.dist_eq] at h₁
  rw [(Weyl.isometry f₀).isometry.dist_eq, dist_comm v u] at h₂
  linarith


/-- The Weyl representation is strongly continuous in its one-particle displacement. -/
theorem weyl_continuous (u : Space) : Continuous (fun f => weyl f u) :=
  Weyl.isometry_strong_continuous u

/-- The Weyl action is jointly continuous in displacement and Fock vector. -/
theorem weyl_joint_continuous : Continuous (fun p : OneParticleSpace × Space => weyl p.1 p.2) :=
  MathPhys.L2.continuous_unitary_apply weyl weyl_continuous

end Fock
