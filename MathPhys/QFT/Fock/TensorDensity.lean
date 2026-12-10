module

public import MathPhys.QFT.Fock.TensorSplit
public import MathPhys.QFT.Fock.TensorSymmetric
public import MathPhys.Analysis.Measure.TensorIndicator
public import MathPhys.Analysis.Measure.RectangleDensity

/-!
# Density of bosonic product tensors

Finite products of one-particle L² vectors span a dense subspace of each
ambient sector. Symmetrized products are dense in the bosonic sector.
The factors may be restricted to any dense one-particle subspace.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace Fock

/-- Density of raw products, by repeated product identification and the proved rectangle criterion. -/
theorem tensor_dense_criterion (n : ℕ) (V : Submodule ℂ (AmbientSector n))
    (hV : IsClosed (V : Set (AmbientSector n))) (hT : ∀ f : Fin n → OneParticleSpace, tensor n f ∈ V) : V = ⊤ := by
  induction n with
  | zero =>
    have h1 : vacuumEmbedding (1 : ℂ) ∈ V := by
      rw [← tensor_zero (fun i => Fin.elim0 i)]
      exact hT _
    apply top_unique
    intro v _
    obtain ⟨c,rfl⟩ := vacuumEmbedding_surjective v
    have h := V.smul_mem c h1
    simpa only [← map_smul,smul_eq_mul,mul_one] using h
  | succ n ih =>
    let U := splitSector n 0
    let W : Submodule ℂ (Lp ℂ 2 ((volume : Measure Momentum).prod (sectorMeasure n))) :=
      V.comap U.symm.toLinearMap
    have hW : IsClosed (W : Set (Lp ℂ 2 ((volume : Measure Momentum).prod (sectorMeasure n)))) := hV.preimage U.symm.continuous
    have htop : W = ⊤ := by
      apply MathPhys.L2.rectangle_dense_criterion volume (sectorMeasure n) W hW
      intro A B hA hB hAf hBf e
      let γ : OneParticleSpace := indicatorConstLp 2 hA hAf (1 : ℂ)
      let L := prepend γ n
      let Z : Submodule ℂ (AmbientSector n) := V.comap L.toLinearMap
      have hZ : IsClosed (Z : Set (AmbientSector n)) := hV.preimage L.continuous
      have hz : Z = ⊤ := by
        apply ih Z hZ
        intro g
        change prepend γ n (tensor n g) ∈ V
        rw [prepend_tensor]
        exact hT _
      have hm : L (indicatorConstLp 2 hB hBf e) ∈ V := by
        have hh : indicatorConstLp 2 hB hBf e ∈ Z := hz ▸ Submodule.mem_top
        exact hh
      change U.symm (indicatorConstLp 2 (hA.prod hB) _ e) ∈ V
      have he : U.symm (MathPhys.L2.tensor γ (indicatorConstLp 2 hB hBf e)) =
          L (indicatorConstLp 2 hB hBf e) := by
        apply U.injective
        rw [U.apply_symm_apply]
        exact (splitSector_prepend n γ _).symm
      rw [← he] at hm
      dsimp only [γ] at hm
      rw [MathPhys.L2.tensor_indicator] at hm
      exact hm
    apply top_unique
    intro v _
    have hm : U v ∈ W := htop ▸ Submodule.mem_top
    change U.symm (U v) ∈ V at hm
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hm

theorem tensor_span_dense (n : ℕ) :
    Dense (Submodule.span ℂ (Set.range (tensor n)) : Set (AmbientSector n)) := by
  have htop : (Submodule.span ℂ (Set.range (tensor n))).topologicalClosure = ⊤ := by
    apply tensor_dense_criterion n _ (Submodule.isClosed_topologicalClosure _)
    intro f
    exact (Submodule.span ℂ (Set.range (tensor n))).le_topologicalClosure (Submodule.subset_span (Set.mem_range_self f))
  rw [dense_iff_closure_eq]
  exact congrArg (fun S : Submodule ℂ (AmbientSector n) => (S : Set (AmbientSector n))) htop

/-- Approximation of each of the finitely many factors uses the constructed joint continuity. -/
theorem tensor_dense_subspace_criterion (n : ℕ) (D : Submodule ℂ OneParticleSpace)
    (hD : Dense (D : Set OneParticleSpace)) (V : Submodule ℂ (AmbientSector n))
    (hV : IsClosed (V : Set (AmbientSector n)))
    (hT : ∀ f : Fin n → D, tensor n (fun i => (f i : OneParticleSpace)) ∈ V) : V = ⊤ := by
  apply tensor_dense_criterion n V hV
  intro f
  have hd : DenseRange (fun g : Fin n → D => (fun i => (g i : OneParticleSpace))) :=
    DenseRange.piMap (fun _ => (denseRange_subtype_val.mpr hD))
  exact hd.induction_on f (hV.preimage (tensorContinuous n).cont) hT

theorem tensor_dense_subspace (n : ℕ) (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) :
    Dense (Submodule.span ℂ (Set.range (fun f : Fin n → D => tensor n (fun i => (f i : OneParticleSpace)))) : Set (AmbientSector n)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply tensor_dense_subspace_criterion n D hD _ (Submodule.isClosed_topologicalClosure _)
  intro f
  exact (Submodule.span ℂ (Set.range (fun f : Fin n → D => tensor n (fun i => (f i : OneParticleSpace))))).le_topologicalClosure
    (Submodule.subset_span (Set.mem_range_self f))

theorem symmetricTensor_dense_subspace_criterion (n : ℕ) (D : Submodule ℂ OneParticleSpace)
    (hD : Dense (D : Set OneParticleSpace)) (V : Submodule ℂ (Sector (n+1)))
    (hV : IsClosed (V : Set (Sector (n+1))))
    (hT : ∀ f : Fin (n+1) → D, symmetricTensor (n+1) (fun i => (f i : OneParticleSpace)) ∈ V) : V = ⊤ := by
  let P := symmetricProjection (n+1)
  let C : Submodule ℂ (AmbientSector (n+1)) := V.comap P.toLinearMap
  have hC : IsClosed (C : Set (AmbientSector (n+1))) := hV.preimage P.continuous
  have ht : C = ⊤ := by
    apply tensor_dense_subspace_criterion (n+1) D hD C hC
    intro f
    exact hT f
  apply top_unique
  intro u _
  let u' : symmetricSector (n+1) := u
  have hu : u'.val ∈ C := ht ▸ Submodule.mem_top
  have he : P u'.val = u' := by
    apply Subtype.ext
    exact symmetrizer_of_fixed (n+1) u'.val u'.property
  change P u'.val ∈ V at hu
  rwa [he] at hu

theorem symmetricTensor_dense_subspace (n : ℕ) (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) :
    Dense (Submodule.span ℂ (Set.range (fun f : Fin (n+1) → D => symmetricTensor (n+1) (fun i => (f i : OneParticleSpace)))) :
      Set (Sector (n+1))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply symmetricTensor_dense_subspace_criterion n D hD _ (Submodule.isClosed_topologicalClosure _)
  intro f
  exact (Submodule.span ℂ (Set.range (fun f : Fin (n+1) → D => symmetricTensor (n+1) (fun i => (f i : OneParticleSpace))))).le_topologicalClosure
    (Submodule.subset_span (Set.mem_range_self f))

end Fock
