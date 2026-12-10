import ExcitationLowerBound.Coherent.Ordering.FiniteCCRContractionExpansion

/-!
# Finite CCRHistory Labels
-/

section

/-! Label-independent positional indices for the original CCR word expansion.
Only the finite combinatorial history indices are reindexed. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

/-- Relabel histories without changing any contracted position. Equality of
list lengths supplies precisely the original Fin identity transports. -/
def finiteWordContractionRelabel : (fs gs fs' gs' : List OneBoson) →
    fs.length = fs'.length → gs.length = gs'.length →
    FiniteWordContraction fs gs ≃ FiniteWordContraction fs' gs'
  | [], _, [], _, _, _ => Equiv.refl _
  | [], _, _::_, _, h, _ => by simp at h
  | _::_, _, [], _, h, _ => by simp at h
  | _::fs, gs, _::fs', gs', hf, hg => by
    let e : Fin gs.length ≃ Fin gs'.length := finCongr hg
    apply Equiv.sumCongr (finiteWordContractionRelabel fs gs fs' gs' (Nat.succ.inj hf) hg)
    exact Equiv.sigmaCongr e (fun i =>
      finiteWordContractionRelabel fs (gs.eraseIdx i.val) fs' (gs'.eraseIdx (e i).val)
        (Nat.succ.inj hf) (by
          rw [List.length_eraseIdx_of_lt i.isLt,List.length_eraseIdx_of_lt (e i).isLt,hg]))

/-- Relabelling preserves the actual number of contracted pairs. -/
theorem finiteWordContractionRelabel_order (fs gs fs' gs' : List OneBoson)
    (hf : fs.length = fs'.length) (hg : gs.length = gs'.length)
    (c : FiniteWordContraction fs gs) :
    finiteWordContractionOrder fs' gs' (finiteWordContractionRelabel fs gs fs' gs' hf hg c) =
      finiteWordContractionOrder fs gs c := by
  induction fs generalizing gs fs' gs' with
  | nil =>
    cases fs' with
    | nil => rfl
    | cons f fs' => simp at hf
  | cons f fs ih =>
    cases fs' with
    | nil => simp at hf
    | cons f' fs' =>
      cases c with
      | inl c =>
        change finiteWordContractionOrder fs' gs'
          (finiteWordContractionRelabel fs gs fs' gs' (Nat.succ.inj hf) hg c) =
            finiteWordContractionOrder fs gs c
        exact ih gs fs' gs' (Nat.succ.inj hf) hg c
      | inr p =>
        obtain ⟨i,c⟩ := p
        let e : Fin gs.length ≃ Fin gs'.length := finCongr hg
        have he : (gs.eraseIdx i.val).length = (gs'.eraseIdx (e i).val).length := by
          rw [List.length_eraseIdx_of_lt i.isLt,List.length_eraseIdx_of_lt (e i).isLt,hg]
        change finiteWordContractionOrder fs' (gs'.eraseIdx (e i).val)
          (finiteWordContractionRelabel fs (gs.eraseIdx i.val) fs' (gs'.eraseIdx (e i).val)
            (Nat.succ.inj hf) he c) + 1 = finiteWordContractionOrder fs (gs.eraseIdx i.val) c + 1
        exact congrArg (fun t : ℕ => t+1) (ih _ _ _ (Nat.succ.inj hf) he c)

/-- A fixed index type depending only on the two word lengths. The zero
one-boson vectors are never used as physical modes or as operator inputs. -/
abbrev FinitePositionalContraction (p q : ℕ) :=
  FiniteWordContraction (List.replicate p (0:OneBoson)) (List.replicate q (0:OneBoson))

/-- The same original positional histories, now on a label-independent finite
index type suitable for interchanging the finite mode and contraction sums. -/
def finiteWordContractionPositionEquiv (fs gs : List OneBoson) :
    FiniteWordContraction fs gs ≃ FinitePositionalContraction fs.length gs.length :=
  finiteWordContractionRelabel fs gs _ _ (by simp) (by simp)

/-- Exact native word expansion on the fixed positional index type. Every
scalar and normal word is still evaluated on the original mode lists. -/
theorem finiteParticle_word_eq_sum_positional (fs gs : List OneBoson) :
    finiteParticleAnnihilationWord fs * finiteParticleCreationWord gs =
      ∑ c : FinitePositionalContraction fs.length gs.length,
        let c' := (finiteWordContractionPositionEquiv fs gs).symm c
        finiteWordContractionWeight fs gs c' •
          (finiteParticleCreationWord (finiteWordContractionCreators fs gs c') *
            finiteParticleAnnihilationWord (finiteWordContractionAnnihilators fs gs c')) := by
  rw [finiteParticle_word_eq_sum_contractions]
  exact ((finiteWordContractionPositionEquiv fs gs).symm.sum_comp
    (fun c => finiteWordContractionWeight fs gs c •
      (finiteParticleCreationWord (finiteWordContractionCreators fs gs c) *
        finiteParticleAnnihilationWord (finiteWordContractionAnnihilators fs gs c)))).symm

/-- Fixed-degree identity transport for actual original mode tuples. -/
def finiteTupleContractionPositionEquiv (p q : ℕ)
    (f : Fin p → OneBoson) (g : Fin q → OneBoson) :
    FiniteWordContraction (List.ofFn f) (List.ofFn g) ≃ FinitePositionalContraction p q :=
  finiteWordContractionRelabel _ _ _ _ (by simp) (by simp)

theorem finiteParticle_tuple_word_eq_sum_positional (p q : ℕ)
    (f : Fin p → OneBoson) (g : Fin q → OneBoson) :
    finiteParticleAnnihilationWord (List.ofFn f) * finiteParticleCreationWord (List.ofFn g) =
      ∑ c : FinitePositionalContraction p q,
        let c' := (finiteTupleContractionPositionEquiv p q f g).symm c
        finiteWordContractionWeight (List.ofFn f) (List.ofFn g) c' •
          (finiteParticleCreationWord (finiteWordContractionCreators (List.ofFn f) (List.ofFn g) c') *
            finiteParticleAnnihilationWord (finiteWordContractionAnnihilators (List.ofFn f) (List.ofFn g) c')) := by
  rw [finiteParticle_word_eq_sum_contractions]
  exact ((finiteTupleContractionPositionEquiv p q f g).symm.sum_comp
    (fun c => finiteWordContractionWeight (List.ofFn f) (List.ofFn g) c •
      (finiteParticleCreationWord (finiteWordContractionCreators (List.ofFn f) (List.ofFn g) c) *
        finiteParticleAnnihilationWord (finiteWordContractionAnnihilators (List.ofFn f) (List.ofFn g) c)))).symm

variable {J : Type*} {d : ℕ}

/-- Literal original tensor-matrix sum contributed by one fixed positional
history. The scalar weights and native words use actual original basis modes. -/
def finiteModePositionalContraction
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (c : FinitePositionalContraction k k) :
    Module.End ℂ (finiteSectorDomain Sector) :=
  ∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d,
    let f := List.ofFn (fun j => b (Sum.inl (K j)))
    let g := List.ofFn (fun j => b (Sum.inl (I j)))
    let c' := (finiteTupleContractionPositionEquiv k k
      (fun j => b (Sum.inl (K j))) (fun j => b (Sum.inl (I j)))).symm c
    retainedTensorMatrix b k B I K • (finiteWordContractionWeight f g c' •
      (finiteParticleCreationWord (finiteWordContractionCreators f g c') *
        finiteParticleAnnihilationWord (finiteWordContractionAnnihilators f g c')))

private theorem finite_sum_rotate {A B C M : Type*}
    [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M] (F : A → B → C → M) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The native antinormal expression is the exact sum over a FIXED finite
positional index, with mode sums interchanged. No grouped trace formula or
symmetry hypothesis is used here. -/
theorem finiteModeAntinormalExpression_sum_positional
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeAntinormalExpression b α k B =
      ((α:ℂ)⁻¹)^(2*k) • ∑ c : FinitePositionalContraction k k,
        finiteModePositionalContraction b k B c := by
  unfold finiteModeAntinormalExpression finiteModePositionalContraction
  simp only [smul_mul_assoc]
  simp_rw [finiteParticle_tuple_word_eq_sum_positional,Finset.smul_sum]
  exact finite_sum_rotate (A := Fin k → Fin d) (B := Fin k → Fin d)
    (C := FinitePositionalContraction k k) (M := Module.End ℂ (finiteSectorDomain Sector)) _

/-- Actual contraction order on the fixed positional index type. -/
@[reducible] def finitePositionalContractionOrder (p q : ℕ) (c : FinitePositionalContraction p q) : ℕ :=
  finiteWordContractionOrder (List.replicate p (0:OneBoson)) (List.replicate q (0:OneBoson)) c

/-- Fixed positional indices have the exact source order multiplicity. -/
theorem finitePositionalContraction_count_order (p q r : ℕ) :
    (∑ c : FinitePositionalContraction p q,
      if finitePositionalContractionOrder p q c = r then (1:ℕ) else 0) =
      p.choose r * q.choose r * r.factorial := by
  simpa only [finitePositionalContractionOrder,List.length_replicate] using
    finiteWordContraction_count_order (List.replicate p (0:OneBoson)) (List.replicate q (0:OneBoson)) r

/-- Reindexing an actual mode tuple preserves its original contraction order. -/
theorem finiteTupleContractionPositionEquiv_order (p q : ℕ)
    (f : Fin p → OneBoson) (g : Fin q → OneBoson)
    (c : FiniteWordContraction (List.ofFn f) (List.ofFn g)) :
    finitePositionalContractionOrder p q (finiteTupleContractionPositionEquiv p q f g c) =
      finiteWordContractionOrder (List.ofFn f) (List.ofFn g) c :=
  finiteWordContractionRelabel_order _ _ _ _ _ _ c

end Spatial.Analysis

end
end

section

/-! Label tracking through the actual positional CCR histories. Auxiliary
labels may be original slot positions; the physical modes and operators remain
those in the already verified native expansion. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

private theorem ofFn_get_cast {A : Type*} (L : List A) (n : ℕ) (h : n = L.length) :
    List.ofFn (fun j : Fin n => L.get (Fin.cast h j)) = L := by
  subst n
  exact List.ofFn_get L

/-- Delete precisely the same original position from an auxiliary label tuple. -/
def contractionEraseLabels {A : Type*} (L : List OneBoson) (i : Fin L.length)
    (G : Fin L.length → A) : Fin (L.eraseIdx i.val).length → A :=
  fun j => ((List.ofFn G).eraseIdx i.val).get (Fin.cast (by
    rw [List.length_eraseIdx_of_lt i.isLt,
      List.length_eraseIdx_of_lt (by simpa only [List.length_ofFn] using i.isLt),List.length_ofFn]) j)

theorem contractionEraseLabels_ofFn {A : Type*} (L : List OneBoson) (i : Fin L.length)
    (G : Fin L.length → A) :
    List.ofFn (contractionEraseLabels L i G) = (List.ofFn G).eraseIdx i.val :=
  ofFn_get_cast _ _ _

theorem contractionEraseLabels_get (L : List OneBoson) (i : Fin L.length) :
    contractionEraseLabels L i L.get = (L.eraseIdx i.val).get := by
  apply List.ofFn_injective
  rw [contractionEraseLabels_ofFn,List.ofFn_get,List.ofFn_get]

theorem contractionEraseLabels_map {A B : Type*} (L : List OneBoson) (i : Fin L.length)
    (G : Fin L.length → A) (f : A → B) :
    contractionEraseLabels L i (f ∘ G) = f ∘ contractionEraseLabels L i G := by
  apply List.ofFn_injective
  rw [contractionEraseLabels_ofFn,←List.map_ofFn (f := G) (g := f),
    ←List.map_ofFn (f := contractionEraseLabels L i G) (g := f),
    contractionEraseLabels_ofFn,List.eraseIdx_map]

structure CCRHistoryLabels (A B : Type*) where
  pairedAnnihilators : List A
  pairedCreators : List B
  annihilators : List A
  creators : List B

/-- Execute the original positional history on arbitrary auxiliary labels. -/
def finiteWordContractionLabels {A B : Type*} : (fs gs : List OneBoson) →
    FiniteWordContraction fs gs → (Fin fs.length → A) → (Fin gs.length → B) → CCRHistoryLabels A B
  | [], _, _, _, G => ⟨[],[],[],List.ofFn G⟩
  | _::fs, gs, Sum.inl c, F, G =>
    let h := finiteWordContractionLabels fs gs c (fun j => F j.succ) G
    {h with annihilators := F 0 :: h.annihilators}
  | _::fs, gs, Sum.inr ⟨i,c⟩, F, G =>
    let h := finiteWordContractionLabels fs (gs.eraseIdx i.val) c (fun j => F j.succ)
      (contractionEraseLabels gs i G)
    ⟨F 0 :: h.pairedAnnihilators, G i :: h.pairedCreators,h.annihilators,h.creators⟩

/-- Paired slots followed by surviving annihilator slots partition the
original annihilator labels, positionally even when values repeat. -/
theorem finiteWordContractionLabels_annihilator_perm {A B : Type*}
    (fs gs : List OneBoson) (c : FiniteWordContraction fs gs)
    (F : Fin fs.length → A) (G : Fin gs.length → B) :
    ((finiteWordContractionLabels fs gs c F G).pairedAnnihilators ++
      (finiteWordContractionLabels fs gs c F G).annihilators).Perm (List.ofFn F) := by
  induction fs generalizing gs with
  | nil => simp [finiteWordContractionLabels]
  | cons f fs ih =>
    cases c with
    | inl c =>
      simp only [finiteWordContractionLabels,List.ofFn_succ]
      exact List.perm_middle.trans ((ih gs c _ G).cons (F 0))
    | inr p =>
      obtain ⟨i,c⟩ := p
      simp only [finiteWordContractionLabels,List.cons_append,List.ofFn_succ]
      exact (ih (gs.eraseIdx i.val) c (fun j => F j.succ) (contractionEraseLabels gs i G)).cons (F 0)

/-- The same history partitions all original creator positions. -/
theorem finiteWordContractionLabels_creator_perm {A B : Type*}
    (fs gs : List OneBoson) (c : FiniteWordContraction fs gs)
    (F : Fin fs.length → A) (G : Fin gs.length → B) :
    ((finiteWordContractionLabels fs gs c F G).pairedCreators ++
      (finiteWordContractionLabels fs gs c F G).creators).Perm (List.ofFn G) := by
  induction fs generalizing gs with
  | nil => simp [finiteWordContractionLabels]
  | cons f fs ih =>
    cases c with
    | inl c => exact ih gs c _ G
    | inr p =>
      obtain ⟨i,c⟩ := p
      simp only [finiteWordContractionLabels,List.cons_append]
      have ht := (ih (gs.eraseIdx i.val) c (fun j => F j.succ)
        (contractionEraseLabels gs i G)).cons (G i)
      rw [contractionEraseLabels_ofFn] at ht
      have hp := List.getElem_cons_eraseIdx_perm (l := List.ofFn G)
        (by simpa only [List.length_ofFn] using i.isLt)
      have he : (List.ofFn G)[i.val]'(by simpa only [List.length_ofFn] using i.isLt) = G i := by
        rw [List.getElem_ofFn]
      rw [he] at hp
      exact ht.trans hp

/-- Both paired lists contain exactly the actual contraction order. -/
theorem finiteWordContractionLabels_paired_lengths {A B : Type*}
    (fs gs : List OneBoson) (c : FiniteWordContraction fs gs)
    (F : Fin fs.length → A) (G : Fin gs.length → B) :
    (finiteWordContractionLabels fs gs c F G).pairedAnnihilators.length = finiteWordContractionOrder fs gs c ∧
      (finiteWordContractionLabels fs gs c F G).pairedCreators.length = finiteWordContractionOrder fs gs c := by
  induction fs generalizing gs with
  | nil => simp [finiteWordContractionLabels,finiteWordContractionOrder]
  | cons f fs ih =>
    cases c with
    | inl c => exact ih gs c _ G
    | inr p =>
      obtain ⟨i,c⟩ := p
      simpa only [finiteWordContractionLabels,finiteWordContractionOrder,List.length_cons] using
        And.intro (congrArg Nat.succ (ih (gs.eraseIdx i.val) c (fun j => F j.succ) (contractionEraseLabels gs i G)).1)
          (congrArg Nat.succ (ih (gs.eraseIdx i.val) c (fun j => F j.succ) (contractionEraseLabels gs i G)).2)

/-- With the actual original labels, the surviving lists are exactly the
native source words, not arbitrary rearrangements of their values. -/
theorem finiteWordContractionLabels_native (fs gs : List OneBoson)
    (c : FiniteWordContraction fs gs) :
    (finiteWordContractionLabels fs gs c fs.get gs.get).annihilators =
      finiteWordContractionAnnihilators fs gs c ∧
    (finiteWordContractionLabels fs gs c fs.get gs.get).creators =
      finiteWordContractionCreators fs gs c := by
  induction fs generalizing gs with
  | nil => simp [finiteWordContractionLabels,finiteWordContractionAnnihilators,
      finiteWordContractionCreators]
  | cons f fs ih =>
    cases c with
    | inl c =>
      simpa only [finiteWordContractionLabels,finiteWordContractionAnnihilators,
        finiteWordContractionCreators,List.get_cons_zero,List.get_cons_succ'] using
          And.intro (congrArg (List.cons f) (ih gs c).1) (ih gs c).2
    | inr p =>
      obtain ⟨i,c⟩ := p
      simpa only [finiteWordContractionLabels,finiteWordContractionAnnihilators,
        finiteWordContractionCreators,List.get_cons_succ',contractionEraseLabels_get] using
          ih (gs.eraseIdx i.val) c

end Spatial.Analysis

end
end
