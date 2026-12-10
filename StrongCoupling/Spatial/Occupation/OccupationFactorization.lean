import StrongCoupling.Spatial.Occupation.OccupationActions

/-!
# Occupation Factorization
-/

section

/-! Finite-mode occupation blocks and their Hilbert-sum factorization on the
original Fock space. The right factor is an actual closed Fock subspace. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace BigOperators Classical
namespace Spatial.Bosons
variable {J : Type*} {d : ℕ}

def finiteModeOccupationEquiv (d : ℕ) (J : Type*) :
    (Fin d ⊕ J →₀ ℕ) ≃ (Fin d → ℕ) × (J →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp.trans
    (Equiv.prodCongr Finsupp.equivFunOnFinite (Equiv.refl _))

def finiteModeBlockFamily (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) (q : J →₀ ℕ) : BosonicFockSpace :=
  occupationFockVector b ((finiteModeOccupationEquiv d J).symm (p,q))

lemma finiteModeBlockFamily_orthonormal (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) : Orthonormal ℂ (finiteModeBlockFamily b p) := by
  apply (occupationFockVector_orthonormal b).comp
    (fun q => (finiteModeOccupationEquiv d J).symm (p,q))
  intro q q' h
  have hh := congrArg (finiteModeOccupationEquiv d J) h
  simpa only [Equiv.apply_symm_apply,Prod.mk.injEq,true_and] using hh

/-- Existing orthogonal-series construction, specialized to a fixed finite
occupation block in the original physical Fock carrier. -/
def finiteModeBlockMap (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) :
    lp (fun _ : J →₀ ℕ => ℂ) 2 →ₗᵢ[ℂ] BosonicFockSpace :=
  (finiteModeBlockFamily_orthonormal b p).orthogonalFamily.linearIsometry

lemma finiteModeBlockMap_single (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) (q : J →₀ ℕ) :
    finiteModeBlockMap b p (lp.single 2 q 1) = finiteModeBlockFamily b p q := by
  rw [finiteModeBlockMap,OrthogonalFamily.linearIsometry_apply_single]
  change (1 : ℂ) • finiteModeBlockFamily b p q = _
  exact one_smul _ _

lemma finiteModeBlockMap_hasSum (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) (f : lp (fun _ : J →₀ ℕ => ℂ) 2) :
    HasSum (fun q => f q • finiteModeBlockFamily b p q) (finiteModeBlockMap b p f) :=
  (finiteModeBlockFamily_orthonormal b p).orthogonalFamily.hasSum_linearIsometry f

lemma finiteModeBlockFamily_cross_inner (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    {p p' : Fin d → ℕ} (hpp : p ≠ p') (q q' : J →₀ ℕ) :
    ⟪finiteModeBlockFamily b p q,finiteModeBlockFamily b p' q'⟫_ℂ = 0 := by
  apply (occupationFockVector_orthonormal b).2
  intro h
  have hh := congrArg (finiteModeOccupationEquiv d J) h
  apply hpp
  simpa only [Equiv.apply_symm_apply] using congrArg Prod.fst hh

lemma finiteModeBlockMap_orthogonal (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    OrthogonalFamily ℂ (fun _ : Fin d → ℕ => lp (fun _ : J →₀ ℕ => ℂ) 2)
      (finiteModeBlockMap b) := by
  intro p p' hpp f g
  have hi (q : J →₀ ℕ) : ⟪finiteModeBlockFamily b p q,finiteModeBlockMap b p' g⟫_ℂ = 0 := by
    have hs := (finiteModeBlockMap_hasSum b p' g).mapL (innerSL ℂ (finiteModeBlockFamily b p q))
    change HasSum (fun q' => ⟪finiteModeBlockFamily b p q,g q' • finiteModeBlockFamily b p' q'⟫_ℂ)
      ⟪finiteModeBlockFamily b p q,finiteModeBlockMap b p' g⟫_ℂ at hs
    simp_rw [inner_smul_right,finiteModeBlockFamily_cross_inner b hpp,mul_zero] at hs
    exact hs.unique hasSum_zero
  have hir (q : J →₀ ℕ) : ⟪finiteModeBlockMap b p' g,finiteModeBlockFamily b p q⟫_ℂ = 0 :=
    inner_eq_zero_symm.1 (hi q)
  have hs := (finiteModeBlockMap_hasSum b p f).mapL (innerSL ℂ (finiteModeBlockMap b p' g))
  change HasSum (fun q => ⟪finiteModeBlockMap b p' g,f q • finiteModeBlockFamily b p q⟫_ℂ)
    ⟪finiteModeBlockMap b p' g,finiteModeBlockMap b p f⟫_ℂ at hs
  simp_rw [inner_smul_right,hir,mul_zero] at hs
  exact inner_eq_zero_symm.1 (hs.unique hasSum_zero)

/-- F(Qh) is a closed subspace of the original Fock space, spanned by the
occupation vectors with zero particles in the finite left modes. -/
def complementOccupationFock (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    ClosedSubmodule ℂ BosonicFockSpace where
  toSubmodule := (finiteModeBlockMap b 0).toLinearMap.range
  isClosed' := (finiteModeBlockMap b 0).isometry.isClosedEmbedding.isClosed_range

def complementOccupationCoordinates (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    complementOccupationFock b ≃ₗᵢ[ℂ] lp (fun _ : J →₀ ℕ => ℂ) 2 :=
  (finiteModeBlockMap b 0).equivRange.symm

/-- Each finite-mode block is an isometric copy of the same actual right Fock. -/
def finiteModeBlockInclusion (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) :
    complementOccupationFock b →ₗᵢ[ℂ] BosonicFockSpace :=
  (finiteModeBlockMap b p).comp (complementOccupationCoordinates b).toLinearIsometry

lemma finiteModeBlockInclusion_orthogonal (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    OrthogonalFamily ℂ (fun _ : Fin d → ℕ => complementOccupationFock b)
      (finiteModeBlockInclusion b) := by
  intro p p' hpp f g
  exact finiteModeBlockMap_orthogonal b hpp
    (complementOccupationCoordinates b f) (complementOccupationCoordinates b g)

lemma complementOccupationFock_eq_closed_span (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    (complementOccupationFock b).toSubmodule =
      (Submodule.span ℂ (Set.range (finiteModeBlockFamily b 0))).topologicalClosure := by
  apply le_antisymm
  · rintro x ⟨f,rfl⟩
    apply mem_closure_of_tendsto (finiteModeBlockMap_hasSum b 0 f)
    apply Filter.Eventually.of_forall
    intro s
    exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self q)))
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.2
      rintro _ ⟨q,rfl⟩
      exact ⟨lp.single 2 q 1,finiteModeBlockMap_single b 0 q⟩
    · exact (complementOccupationFock b).isClosed

lemma finiteModeBlockInclusion_basis (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) (q : J →₀ ℕ) :
    finiteModeBlockInclusion b p ((complementOccupationCoordinates b).symm (lp.single 2 q 1)) =
      finiteModeBlockFamily b p q := by
  change finiteModeBlockMap b p (complementOccupationCoordinates b
    ((complementOccupationCoordinates b).symm (lp.single 2 q 1))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,finiteModeBlockMap_single]

lemma finiteModeBlockInclusion_total (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    ⊤ ≤ (⨆ p : Fin d → ℕ, (finiteModeBlockInclusion b p).toLinearMap.range).topologicalClosure := by
  have hs : Submodule.span ℂ (Set.range (occupationFockHilbertBasis b)) ≤
      ⨆ p : Fin d → ℕ, (finiteModeBlockInclusion b p).toLinearMap.range := by
    apply Submodule.span_le.2
    rintro _ ⟨m,rfl⟩
    rw [occupationFockHilbertBasis_apply]
    let p := (finiteModeOccupationEquiv d J m).1
    let q := (finiteModeOccupationEquiv d J m).2
    apply le_iSup (fun p : Fin d → ℕ => (finiteModeBlockInclusion b p).toLinearMap.range) p
    refine ⟨(complementOccupationCoordinates b).symm (lp.single 2 q 1),?_⟩
    change finiteModeBlockInclusion b p ((complementOccupationCoordinates b).symm (lp.single 2 q 1)) = occupationFockVector b m
    rw [finiteModeBlockInclusion_basis]
    change occupationFockVector b ((finiteModeOccupationEquiv d J).symm
      ((finiteModeOccupationEquiv d J m).1,(finiteModeOccupationEquiv d J m).2)) = _
    rw [Prod.mk.eta,Equiv.symm_apply_apply]
  have hc := Submodule.topologicalClosure_mono hs
  rwa [(occupationFockHilbertBasis b).dense_span] at hc

theorem finiteModeOccupationHilbertSum (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    IsHilbertSum ℂ (fun _ : Fin d → ℕ => complementOccupationFock b) (finiteModeBlockInclusion b) :=
  IsHilbertSum.mk (finiteModeBlockInclusion_orthogonal b) (finiteModeBlockInclusion_total b)

/-- Exactly F(h) ≃ ℓ²(N₀^d; F(Qh)), with both Fock factors realized inside
original physical Fock space. No abstract tensor carrier is introduced. -/
def finiteModeFockFactorization (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    BosonicFockSpace ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℕ => complementOccupationFock b) 2 :=
  (finiteModeOccupationHilbertSum b).linearIsometryEquiv

lemma finiteModeFockFactorization_basis (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) (q : J →₀ ℕ) :
    finiteModeFockFactorization b (finiteModeBlockFamily b p q) =
      lp.single 2 p ((complementOccupationCoordinates b).symm (lp.single 2 q 1)) := by
  apply (finiteModeFockFactorization b).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  change _ = (finiteModeOccupationHilbertSum b).linearIsometryEquiv.symm _
  rw [IsHilbertSum.linearIsometryEquiv_symm_apply_single,finiteModeBlockInclusion_basis]

lemma finiteModeOccupationEquiv_fst_apply (m : Fin d ⊕ J →₀ ℕ) (i : Fin d) :
    (finiteModeOccupationEquiv d J m).1 i = m (Sum.inl i) := rfl

lemma finiteModeOccupationEquiv_snd_apply (m : Fin d ⊕ J →₀ ℕ) (j : J) :
    (finiteModeOccupationEquiv d J m).2 j = m (Sum.inr j) := rfl

lemma finiteModeOccupationEquiv_symm_inl (p : Fin d → ℕ) (q : J →₀ ℕ) (i : Fin d) :
    (finiteModeOccupationEquiv d J).symm (p,q) (Sum.inl i) = p i := rfl

lemma finiteModeOccupationEquiv_symm_inr (p : Fin d → ℕ) (q : J →₀ ℕ) (j : J) :
    (finiteModeOccupationEquiv d J).symm (p,q) (Sum.inr j) = q j := rfl

lemma finiteModeOccupation_particle_number (p : Fin d → ℕ) (q : J →₀ ℕ) :
    ((finiteModeOccupationEquiv d J).symm (p,q)).sum (fun _ k => k) =
      (∑ i, p i)+q.sum (fun _ k => k) := by
  change (Finsupp.sumElim (Finsupp.equivFunOnFinite.symm p) q).sum (fun _ k => k) = _
  rw [Finsupp.sum_sumElim]
  congr 1
  exact Finsupp.sum_fintype _ _ (by simp)

lemma finiteModeOccupationEquiv_increment_inl (m : Fin d ⊕ J →₀ ℕ) (i : Fin d) :
    finiteModeOccupationEquiv d J (m+Finsupp.single (Sum.inl i) 1) =
      (Function.update (finiteModeOccupationEquiv d J m).1 i ((finiteModeOccupationEquiv d J m).1 i+1),
        (finiteModeOccupationEquiv d J m).2) := by
  apply Prod.ext
  · funext k
    simp only [finiteModeOccupationEquiv_fst_apply,Function.update_apply]
    by_cases hk : k = i
    · subst k
      simp [Finsupp.add_apply]
    · simp [Finsupp.add_apply,hk]
  · apply Finsupp.ext
    intro j
    rw [finiteModeOccupationEquiv_snd_apply,finiteModeOccupationEquiv_snd_apply]
    simp [Finsupp.add_apply]

lemma finiteModeOccupation_increment_inl (p : Fin d → ℕ) (q : J →₀ ℕ) (i : Fin d) :
    (finiteModeOccupationEquiv d J).symm (p,q)+Finsupp.single (Sum.inl i) 1 =
      (finiteModeOccupationEquiv d J).symm (Function.update p i (p i+1),q) := by
  apply (finiteModeOccupationEquiv d J).injective
  rw [finiteModeOccupationEquiv_increment_inl,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- The finite-mode creator changes only the left occupation coordinate. -/
theorem finiteModeFockFactorization_creation_coordinates
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) (q : J →₀ ℕ) (i : Fin d) :
    ∃ hu : finiteModeBlockFamily b p q ∈ (ordinaryCreation (b (Sum.inl i))).domain,
      finiteModeFockFactorization b (ordinaryCreation (b (Sum.inl i)) ⟨finiteModeBlockFamily b p q,hu⟩) =
        (Real.sqrt (p i+1 : ℕ) : ℂ) • lp.single 2 (Function.update p i (p i+1))
          ((complementOccupationCoordinates b).symm (lp.single 2 q 1)) := by
  have hg := occupationFock_creation_graph b ((finiteModeOccupationEquiv d J).symm (p,q)) (Sum.inl i)
  rw [finiteModeOccupationEquiv_symm_inl,finiteModeOccupation_increment_inl] at hg
  let hu := (ordinaryCreation (b (Sum.inl i))).mem_domain_of_mem_graph hg
  refine ⟨hu,?_⟩
  have hv := (ordinaryCreation (b (Sum.inl i))).mem_graph_snd_inj
    ((ordinaryCreation (b (Sum.inl i))).mem_graph ⟨finiteModeBlockFamily b p q,hu⟩) hg rfl
  rw [hv,map_smul]
  congr 1
  exact finiteModeFockFactorization_basis b (Function.update p i (p i+1)) q

/-- The annihilator likewise acts only on the finite left coordinate. -/
theorem finiteModeFockFactorization_annihilation_coordinates
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) (q : J →₀ ℕ) (i : Fin d) :
    ∃ hu : finiteModeBlockFamily b (Function.update p i (p i+1)) q ∈ (ordinaryAnnihilation (b (Sum.inl i))).domain,
      finiteModeFockFactorization b (ordinaryAnnihilation (b (Sum.inl i))
        ⟨finiteModeBlockFamily b (Function.update p i (p i+1)) q,hu⟩) =
        (Real.sqrt (p i+1 : ℕ) : ℂ) • lp.single 2 p
          ((complementOccupationCoordinates b).symm (lp.single 2 q 1)) := by
  have hg := occupationFock_annihilation_increment_graph b ((finiteModeOccupationEquiv d J).symm (p,q)) (Sum.inl i)
  rw [finiteModeOccupationEquiv_symm_inl,finiteModeOccupation_increment_inl] at hg
  let hu := (ordinaryAnnihilation (b (Sum.inl i))).mem_domain_of_mem_graph hg
  refine ⟨hu,?_⟩
  have hv := (ordinaryAnnihilation (b (Sum.inl i))).mem_graph_snd_inj
    ((ordinaryAnnihilation (b (Sum.inl i))).mem_graph
      ⟨finiteModeBlockFamily b (Function.update p i (p i+1)) q,hu⟩) hg rfl
  rw [hv,map_smul]
  congr 1
  exact finiteModeFockFactorization_basis b p q

/-- Source N=N_P+N_Q on the common finite occupation core. -/
theorem finiteModeFockFactorization_number_coordinates
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ) (q : J →₀ ℕ) :
    ∃ hu : finiteModeBlockFamily b p q ∈ numberOperator.domain,
      finiteModeFockFactorization b (numberOperator ⟨finiteModeBlockFamily b p q,hu⟩) =
        (((∑ i, p i)+q.sum (fun _ k => k) : ℕ) : ℂ) •
          lp.single 2 p ((complementOccupationCoordinates b).symm (lp.single 2 q 1)) := by
  have hg := occupationFock_number_graph b ((finiteModeOccupationEquiv d J).symm (p,q))
  rw [finiteModeOccupation_particle_number] at hg
  let hu := numberOperator.mem_domain_of_mem_graph hg
  refine ⟨hu,?_⟩
  have hv := numberOperator.mem_graph_snd_inj (numberOperator.mem_graph ⟨finiteModeBlockFamily b p q,hu⟩) hg rfl
  rw [hv,map_smul]
  congr 1
  exact finiteModeFockFactorization_basis b p q

/-- Any prescribed finite orthonormal family admits the adapted full basis
used by the factorization; this is proved, not a supplied spectral packet. -/
theorem exists_finiteMode_adapted_basis (e : Fin d → OneBoson) (he : Orthonormal ℂ e) :
    ∃ K : Type, ∃ b : HilbertBasis (Fin d ⊕ K) ℂ OneBoson, ∀ i, b (Sum.inl i) = e i := by
  obtain ⟨w,B,hew,hB⟩ := he.toSubtypeRange.exists_hilbertBasis_extension
  let f : Fin d → w := fun i => ⟨e i,hew (Set.mem_range_self i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact he.linearIndependent.injective (congrArg Subtype.val hij)
  let K := {x : w // x ∉ Set.range f}
  let E : Fin d ⊕ K ≃ w :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl K)).trans
      (Equiv.Set.sumCompl (Set.range f))
  let v : Fin d ⊕ K → OneBoson := B ∘ E
  have hv : Orthonormal ℂ v := B.orthonormal.comp E E.injective
  have htotal : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    have hzero : B.repr x = 0 := by
      apply lp.ext
      funext k
      change B.repr x k = 0
      rw [B.repr_apply_apply]
      have hh := (Submodule.mem_orthogonal _ _).1 hx _
        (Submodule.subset_span (Set.mem_range_self (E.symm k)))
      change ⟪B (E (E.symm k)),x⟫_ℂ = 0 at hh
      simpa only [Equiv.apply_symm_apply] using hh
    have hh := congrArg B.repr.symm hzero
    simpa only [LinearIsometryEquiv.symm_apply_apply,map_zero] using hh
  refine ⟨K,HilbertBasis.mkOfOrthogonalEqBot hv htotal,?_⟩
  intro i
  rw [show HilbertBasis.mkOfOrthogonalEqBot hv htotal (Sum.inl i) = v (Sum.inl i) from
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv htotal) (Sum.inl i)]
  change B (f i) = e i
  rw [congrFun hB (f i)]

/-- Every finite-dimensional one-particle subspace admits the required
basis adaptation; no basis of its complement is assumed by the consumer. -/
theorem exists_finiteSubspace_adapted_basis (P : Submodule ℂ OneBoson) [FiniteDimensional ℂ P] :
    ∃ K : Type, ∃ b : HilbertBasis (Fin (Module.finrank ℂ P) ⊕ K) ℂ OneBoson,
      Submodule.span ℂ (Set.range (fun i : Fin (Module.finrank ℂ P) => b (Sum.inl i))) = P := by
  let c : OrthonormalBasis (Fin (Module.finrank ℂ P)) ℂ P := stdOrthonormalBasis ℂ P
  clear_value c
  let e : Fin (Module.finrank ℂ P) → OneBoson := fun i => (c i).val
  have he : Orthonormal ℂ e := by
    refine ⟨fun i => c.orthonormal.norm_eq_one i,?_⟩
    intro i j hij
    exact c.orthonormal.2 hij
  obtain ⟨K,b,hb⟩ := exists_finiteMode_adapted_basis e he
  refine ⟨K,b,?_⟩
  have hspan : Submodule.span ℂ (Set.range e) = P := by
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨i,rfl⟩
      exact (c i).property
    · intro x hx
      have hsum : (∑ i, c.repr ⟨x,hx⟩ i • e i) = x := by
        simpa only [map_sum,map_smul,Submodule.subtype_apply] using
          congrArg P.subtype (c.sum_repr ⟨x,hx⟩)
      rw [← hsum]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  simpa only [hb] using hspan

/-- The right basis spans exactly the orthogonal complement of the finite
left one-particle space. -/
theorem finiteMode_right_space (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) :
    (Submodule.span ℂ (Set.range (fun j : J => b (Sum.inr j)))).topologicalClosure =
      (Submodule.span ℂ (Set.range (fun i : Fin d => b (Sum.inl i))))ᗮ := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.2
      rintro _ ⟨j,rfl⟩
      apply (Submodule.mem_orthogonal _ _).2
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        exact b.orthonormal.2 (by simp)
      | zero => simp
      | add x y _ _ hx hy => simp [inner_add_left,hx,hy]
      | smul a x _ hx => simp [inner_smul_left,hx]
    · exact Submodule.isClosed_orthogonal _
  · intro x hx
    apply mem_closure_of_tendsto (b.hasSum_repr x)
    apply Filter.Eventually.of_forall
    intro s
    apply Submodule.sum_mem
    intro k _
    cases k with
    | inl i =>
      have hi : b.repr x (Sum.inl i) = 0 := by
        rw [b.repr_apply_apply]
        exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span (Set.mem_range_self i))
      rw [hi,zero_smul]
      exact Submodule.zero_mem _
    | inr j =>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

end Spatial.Bosons

end
end
