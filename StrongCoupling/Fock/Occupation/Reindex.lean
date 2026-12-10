module

public import StrongCoupling.Fock.Occupation.NumberRoot

/-!
# Reindexing an occupation basis

Relabeling modes and occupations by the same equivalence preserves
the normalized Fock vector. The proof compares the ordered labels
before projection and the factorials in the sector normalization.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Fock

variable {I J : Type*}

/-- A mode relabeling carries along the number of occurrences of each label. -/
theorem labelOccupation_comp_equiv (e : J ≃ I) {r : ℕ} (s : Fin r → J) (j : J) :
    labelOccupation (e ∘ s) (e j) = labelOccupation s j := by
  rw [labelOccupation_apply, labelOccupation_apply]
  simp only [Function.comp_apply, e.injective.eq_iff]

/-- The physical vector depends only on the occupation of each one-particle mode. -/
theorem occupationFockVector_reindex (b : HilbertBasis I ℂ OneParticleSpace)
    (b' : HilbertBasis J ℂ OneParticleSpace) (e : J ≃ I) (he : ∀ j, b' j = b (e j))
    (m : I →₀ ℕ) (m' : J →₀ ℕ) (hm : ∀ j, m' j = m (e j)) :
    occupationFockVector b' m' = occupationFockVector b m := by
  let r := m'.sum (fun _ n => n)
  let q : OccupationSectorIndex J r := ⟨m', rfl⟩
  let s := occupationSectorLabels r q
  have hl : labelOccupation (e ∘ s) = m := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [labelOccupation_comp_equiv, show labelOccupation s = m' from occupationSectorLabels_spec r q]
    exact hm j
  have hr : m.sum (fun _ n => n) = r := by
    rw [← hl, labelOccupation_particle_number]
  let p : OccupationSectorIndex I r := ⟨m, hr⟩
  have hf : (∏ j ∈ m'.support, (m' j).factorial) = ∏ i ∈ m.support, (m i).factorial := by
    refine Finset.prod_equiv e ?_ ?_
    · intro j
      simp only [Finsupp.mem_support_iff, hm]
    · intro j _
      rw [hm]
  have hn : occupationSectorNormalization r q = occupationSectorNormalization r p := by
    simp only [occupationSectorNormalization, p, q, hf]
  have hs := symmetrizedTensor_eq_of_labelOccupation_eq b (e ∘ s) (occupationSectorLabels r p)
    (hl.trans (occupationSectorLabels_spec r p).symm)
  have hv : occupationSectorVector b' r q = occupationSectorVector b r p := by
    apply (sectorRealization r).injective
    apply Subtype.ext
    rw [occupationSectorVector_kernel, occupationSectorVector_kernel,
      occupationKernelVector, occupationKernelVector, hn]
    simp_rw [he]
    exact congrArg (fun x : AmbientSector r => (occupationSectorNormalization r p : ℂ) • x) hs
  exact (occupationFockVector_at_sector b' r q).trans
    ((congrArg (lp.single 2 r) hv).trans (occupationFockVector_at_sector b r p).symm)

end Fock

end
