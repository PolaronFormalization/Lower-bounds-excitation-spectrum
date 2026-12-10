import ExcitationLowerBound.Coherent.Ordering.FiniteCCRHistoryLabels

/-!
# Finite CCRCanonical Labels
-/

section

/-! Naturality of positional history labels and their exact original scalar
weights. Reindexing auxiliary slots does not change any native operator. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

/-- A change of label values acts separately on the two original slot groups. -/
def CCRHistoryLabels.map {A B A' B' : Type*} (f : A → A') (g : B → B')
    (h : CCRHistoryLabels A B) : CCRHistoryLabels A' B' :=
  ⟨h.pairedAnnihilators.map f,h.pairedCreators.map g,h.annihilators.map f,h.creators.map g⟩

theorem finiteWordContractionLabels_map {A B A' B' : Type*}
    (fs gs : List OneBoson) (c : FiniteWordContraction fs gs)
    (F : Fin fs.length → A) (G : Fin gs.length → B) (f : A → A') (g : B → B') :
    finiteWordContractionLabels fs gs c (f ∘ F) (g ∘ G) =
      CCRHistoryLabels.map f g (finiteWordContractionLabels fs gs c F G) := by
  induction fs generalizing gs with
  | nil => simp only [finiteWordContractionLabels,CCRHistoryLabels.map,List.map_nil,List.map_ofFn]
  | cons a fs ih =>
    cases c with
    | inl c =>
      exact (congrArg (fun h : CCRHistoryLabels A' B' =>
        {h with annihilators := f (F 0) :: h.annihilators})
        (ih gs c (fun j => F j.succ) G)).trans (by rfl)
    | inr p =>
      obtain ⟨i,c⟩ := p
      dsimp only [finiteWordContractionLabels]
      rw [contractionEraseLabels_map]
      exact (congrArg (fun h : CCRHistoryLabels A' B' =>
        (⟨f (F 0) :: h.pairedAnnihilators,g (G i) :: h.pairedCreators,h.annihilators,h.creators⟩ : CCRHistoryLabels A' B'))
        (ih (gs.eraseIdx i.val) c (fun j => F j.succ) (contractionEraseLabels gs i G))).trans (by rfl)

/-- Identity transport of tuple indices changes no enumerated label list. -/
theorem ofFn_comp_finCongr {A : Type*} {m n : ℕ} (h : m=n) (F : Fin n → A) :
    List.ofFn (F ∘ finCongr h) = List.ofFn F := by
  cases h
  rfl

/-- Erasing an original position commutes with its identity degree transport. -/
theorem contractionEraseLabels_cast {A : Type*} (L L' : List OneBoson)
    (h : L.length=L'.length) (i : Fin L.length) (G : Fin L'.length → A)
    (hd : (L.eraseIdx i.val).length = (L'.eraseIdx ((finCongr h) i).val).length) :
    contractionEraseLabels L' ((finCongr h) i) G ∘ finCongr hd =
      contractionEraseLabels L i (G ∘ finCongr h) := by
  apply List.ofFn_injective
  rw [ofFn_comp_finCongr,contractionEraseLabels_ofFn,contractionEraseLabels_ofFn,ofFn_comp_finCongr]
  rfl

/-- Relabeling the reference history preserves its execution on the original
auxiliary labels, including the exact paired and surviving slot order. -/
theorem finiteWordContractionLabels_relabel {A B : Type*}
    (fs gs fs' gs' : List OneBoson) (hf : fs.length=fs'.length) (hg : gs.length=gs'.length)
    (c : FiniteWordContraction fs gs) (F : Fin fs'.length → A) (G : Fin gs'.length → B) :
    finiteWordContractionLabels fs' gs' (finiteWordContractionRelabel fs gs fs' gs' hf hg c) F G =
      finiteWordContractionLabels fs gs c (F ∘ finCongr hf) (G ∘ finCongr hg) := by
  induction fs generalizing gs fs' gs' with
  | nil =>
    cases fs' with
    | nil =>
      simp only [finiteWordContractionLabels,ofFn_comp_finCongr]
    | cons f fs' => simp at hf
  | cons f fs ih =>
    cases fs' with
    | nil => simp at hf
    | cons f' fs' =>
      cases c with
      | inl c =>
        change (fun h : CCRHistoryLabels A B => {h with annihilators := F 0 :: h.annihilators})
          (finiteWordContractionLabels fs' gs'
            (finiteWordContractionRelabel fs gs fs' gs' (Nat.succ.inj hf) hg c)
            (fun j => F j.succ) G) =
          (fun h : CCRHistoryLabels A B => {h with annihilators := F 0 :: h.annihilators})
          (finiteWordContractionLabels fs gs c
            ((fun j => F j.succ) ∘ finCongr (Nat.succ.inj hf)) (G ∘ finCongr hg))
        exact congrArg (fun h : CCRHistoryLabels A B => {h with annihilators := F 0 :: h.annihilators})
          (ih gs fs' gs' (Nat.succ.inj hf) hg c (fun j => F j.succ) G)
      | inr p =>
        obtain ⟨i,c⟩ := p
        let e : Fin gs.length ≃ Fin gs'.length := finCongr hg
        have hd : (gs.eraseIdx i.val).length = (gs'.eraseIdx (e i).val).length := by
          rw [List.length_eraseIdx_of_lt i.isLt,List.length_eraseIdx_of_lt (e i).isLt,hg]
        have ht := ih (gs.eraseIdx i.val) fs' (gs'.eraseIdx (e i).val)
          (Nat.succ.inj hf) hd c (fun j => F j.succ) (contractionEraseLabels gs' (e i) G)
        rw [contractionEraseLabels_cast gs gs' hg i G hd] at ht
        exact congrArg (fun h : CCRHistoryLabels A B =>
          (⟨F 0 :: h.pairedAnnihilators,G (e i) :: h.pairedCreators,h.annihilators,h.creators⟩ : CCRHistoryLabels A B)) ht

/-- Native contraction weight is exactly the product of its paired mode
inner products, in the original annihilator processing order. -/
theorem finiteWordContractionLabels_native_weight (fs gs : List OneBoson)
    (c : FiniteWordContraction fs gs) :
    finiteWordContractionWeight fs gs c =
      (List.zipWith (fun f g : OneBoson => ⟪f,g⟫_ℂ)
        (finiteWordContractionLabels fs gs c fs.get gs.get).pairedAnnihilators
        (finiteWordContractionLabels fs gs c fs.get gs.get).pairedCreators).prod := by
  induction fs generalizing gs with
  | nil => rfl
  | cons f fs ih =>
    cases c with
    | inl c =>
      simpa only [finiteWordContractionWeight,finiteWordContractionLabels,List.get_cons_succ'] using ih gs c
    | inr p =>
      obtain ⟨i,c⟩ := p
      simp only [finiteWordContractionWeight,finiteWordContractionLabels,
        List.get_cons_zero,List.get_cons_succ',contractionEraseLabels_get,
        List.zipWith_cons_cons,List.prod_cons]
      rw [ih]

end Spatial.Analysis

end
end

section

/-! The actual original slot permutations determined by each positional CCR
history. Paired slots come first, in matching order, then surviving slots. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

/-- Execute a positional history on its original slot indices. -/
def finitePositionalHistoryLabels (p q : ℕ) (c : FinitePositionalContraction p q) :
    CCRHistoryLabels (Fin p) (Fin q) :=
  finiteWordContractionLabels (List.replicate p (0:OneBoson)) (List.replicate q (0:OneBoson)) c
    (finCongr (show (List.replicate p (0:OneBoson)).length=p by simp))
    (finCongr (show (List.replicate q (0:OneBoson)).length=q by simp))

theorem finitePositionalHistoryLabels_annihilator_perm (p q : ℕ)
    (c : FinitePositionalContraction p q) :
    ((finitePositionalHistoryLabels p q c).pairedAnnihilators ++
      (finitePositionalHistoryLabels p q c).annihilators).Perm (List.finRange p) := by
  have h := finiteWordContractionLabels_annihilator_perm
    (List.replicate p (0:OneBoson)) (List.replicate q (0:OneBoson)) c
    (finCongr (show (List.replicate p (0:OneBoson)).length=p by simp))
    (finCongr (show (List.replicate q (0:OneBoson)).length=q by simp))
  have he : List.ofFn (finCongr (show (List.replicate p (0:OneBoson)).length=p by simp)) =
      List.finRange p := by
    exact (ofFn_comp_finCongr _ (id : Fin p → Fin p)).trans (List.ofFn_id p)
  exact he ▸ h

theorem finitePositionalHistoryLabels_creator_perm (p q : ℕ)
    (c : FinitePositionalContraction p q) :
    ((finitePositionalHistoryLabels p q c).pairedCreators ++
      (finitePositionalHistoryLabels p q c).creators).Perm (List.finRange q) := by
  have h := finiteWordContractionLabels_creator_perm
    (List.replicate p (0:OneBoson)) (List.replicate q (0:OneBoson)) c
    (finCongr (show (List.replicate p (0:OneBoson)).length=p by simp))
    (finCongr (show (List.replicate q (0:OneBoson)).length=q by simp))
  have he : List.ofFn (finCongr (show (List.replicate q (0:OneBoson)).length=q by simp)) =
      List.finRange q := by
    exact (ofFn_comp_finCongr _ (id : Fin q → Fin q)).trans (List.ofFn_id q)
  exact he ▸ h

theorem finitePositionalHistoryLabels_paired_lengths (p q : ℕ)
    (c : FinitePositionalContraction p q) :
    (finitePositionalHistoryLabels p q c).pairedAnnihilators.length = finitePositionalContractionOrder p q c ∧
      (finitePositionalHistoryLabels p q c).pairedCreators.length = finitePositionalContractionOrder p q c :=
  finiteWordContractionLabels_paired_lengths _ _ c _ _

/-- Enumerating a permutation of the original slots gives an actual Fin
permutation. No ordering or uniqueness of the mode VALUES is required. -/
def ccrSlotPermutation {n : ℕ} (L : List (Fin n)) (h : L.Perm (List.finRange n)) :
    Equiv.Perm (Fin n) :=
  let hl : L.length=n := h.length_eq.trans List.length_finRange
  let f : Fin n → Fin n := L.get ∘ finCongr hl.symm
  Equiv.ofBijective f (by
    have hn : L.Nodup := h.nodup_iff.mpr (List.nodup_finRange n)
    have hi : Function.Injective f := hn.injective_get.comp (finCongr hl.symm).injective
    exact ⟨hi,Finite.surjective_of_injective hi⟩)

theorem ccrSlotPermutation_ofFn {n : ℕ} (L : List (Fin n)) (h : L.Perm (List.finRange n)) :
    List.ofFn (ccrSlotPermutation L h) = L := by
  change List.ofFn (L.get ∘ finCongr (h.length_eq.trans List.length_finRange).symm) = L
  rw [ofFn_comp_finCongr,List.ofFn_get]

/-- Independent original annihilator slot permutation, paired slots first. -/
def finiteHistoryAnnihilatorPermutation (p q : ℕ) (c : FinitePositionalContraction p q) :
    Equiv.Perm (Fin p) :=
  ccrSlotPermutation _ (finitePositionalHistoryLabels_annihilator_perm p q c)

/-- Independent original creator slot permutation with the matching paired
order; it need not be the same permutation as in the annihilator group. -/
def finiteHistoryCreatorPermutation (p q : ℕ) (c : FinitePositionalContraction p q) :
    Equiv.Perm (Fin q) :=
  ccrSlotPermutation _ (finitePositionalHistoryLabels_creator_perm p q c)

theorem finiteHistoryAnnihilatorPermutation_map (p q : ℕ) (c : FinitePositionalContraction p q)
    {A : Type*} (F : Fin p → A) :
    List.ofFn (F ∘ finiteHistoryAnnihilatorPermutation p q c) =
      (finitePositionalHistoryLabels p q c).pairedAnnihilators.map F ++
        (finitePositionalHistoryLabels p q c).annihilators.map F := by
  rw [←List.map_ofFn,finiteHistoryAnnihilatorPermutation,ccrSlotPermutation_ofFn,List.map_append]

theorem finiteHistoryCreatorPermutation_map (p q : ℕ) (c : FinitePositionalContraction p q)
    {A : Type*} (G : Fin q → A) :
    List.ofFn (G ∘ finiteHistoryCreatorPermutation p q c) =
      (finitePositionalHistoryLabels p q c).pairedCreators.map G ++
        (finitePositionalHistoryLabels p q c).creators.map G := by
  rw [←List.map_ofFn,finiteHistoryCreatorPermutation,ccrSlotPermutation_ofFn,List.map_append]

/-- Execution on actual physical mode tuples is the evaluation of the same
fixed positional labels; no mode-dependent choice of permutation is made. -/
theorem finiteTupleContractionLabels_native (p q : ℕ) (c : FinitePositionalContraction p q)
    (f : Fin p → OneBoson) (g : Fin q → OneBoson) :
    finiteWordContractionLabels (List.ofFn f) (List.ofFn g)
      ((finiteTupleContractionPositionEquiv p q f g).symm c) (List.ofFn f).get (List.ofFn g).get =
      CCRHistoryLabels.map f g (finitePositionalHistoryLabels p q c) := by
  let fs := List.replicate p (0:OneBoson)
  let gs := List.replicate q (0:OneBoson)
  let e := finiteTupleContractionPositionEquiv p q f g
  let ep : Fin fs.length ≃ Fin p := finCongr (by simp [fs])
  let eq : Fin gs.length ≃ Fin q := finCongr (by simp [gs])
  have hF : (f ∘ ep) ∘ finCongr (show (List.ofFn f).length=fs.length by simp [fs]) =
      (List.ofFn f).get := by
    funext j
    rw [List.get_ofFn]
    rfl
  have hG : (g ∘ eq) ∘ finCongr (show (List.ofFn g).length=gs.length by simp [gs]) =
      (List.ofFn g).get := by
    funext j
    rw [List.get_ofFn]
    rfl
  have ht := finiteWordContractionLabels_relabel (List.ofFn f) (List.ofFn g) fs gs
    (by simp [fs]) (by simp [gs]) (e.symm c) (f ∘ ep) (g ∘ eq)
  have he : finiteWordContractionRelabel (List.ofFn f) (List.ofFn g) fs gs
      (by simp [fs]) (by simp [gs]) (e.symm c) = c := e.apply_symm_apply c
  rw [he,hF,hG] at ht
  exact ht.symm.trans (finiteWordContractionLabels_map fs gs c ep eq f g)

theorem finitePositionalHistoryLabels_lengths (p q : ℕ) (c : FinitePositionalContraction p q) :
    (finitePositionalHistoryLabels p q c).annihilators.length + finitePositionalContractionOrder p q c = p ∧
    (finitePositionalHistoryLabels p q c).creators.length + finitePositionalContractionOrder p q c = q := by
  have hA := (finitePositionalHistoryLabels_annihilator_perm p q c).length_eq
  have hC := (finitePositionalHistoryLabels_creator_perm p q c).length_eq
  have hp := finitePositionalHistoryLabels_paired_lengths p q c
  simp only [List.length_append,List.length_finRange,hp.1,hp.2] at hA hC
  omega

theorem finitePositionalContractionOrder_le (p q : ℕ) (c : FinitePositionalContraction p q) :
    finitePositionalContractionOrder p q c ≤ p ∧ finitePositionalContractionOrder p q c ≤ q := by
  have h := finitePositionalHistoryLabels_lengths p q c
  omega

end Spatial.Analysis

end
end

section

/-! Evaluating fixed positional histories after their original slot
permutations. This identifies actual paired and surviving physical modes. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

variable {d : ℕ}

theorem prependModeIndices_ofFn (n r : ℕ) (a : Fin r → Fin d) (I : Fin n → Fin d) :
    List.ofFn (prependModeIndices n r a I) = List.ofFn a ++ List.ofFn I := by
  induction r with
  | zero => simp [prependModeIndices]
  | succ r ih =>
    simp only [prependModeIndices,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.cons_append]
    exact congrArg (List.cons (a 0)) (ih (fun j => a j.succ))

theorem prependModeIndices_map_ofFn {A : Type*} (n r : ℕ) (a : Fin r → Fin d)
    (I : Fin n → Fin d) (f : Fin d → A) :
    List.ofFn (f ∘ prependModeIndices n r a I) = List.ofFn (f ∘ a) ++ List.ofFn (f ∘ I) := by
  rw [←List.map_ofFn (f := prependModeIndices n r a I) (g := f),prependModeIndices_ofFn,
    List.map_append,List.map_ofFn,List.map_ofFn]

/-- Inverting the permutation whose list is P++S assigns the canonical
prefix to P and the canonical remaining tuple to S, exactly. -/
theorem ccrSlotPermutation_split {A : Type*} {n r : ℕ}
    (P S : List (Fin (n+r))) (σ : Equiv.Perm (Fin (n+r)))
    (hσ : List.ofFn σ = P ++ S) (hP : P.length=r)
    (F : Fin (n+r) → A) (a : List A) (I : List A)
    (ha : a.length=r) (hF : List.ofFn F=a++I) :
    P.map (F ∘ σ.symm) = a ∧ S.map (F ∘ σ.symm) = I := by
  have h : P.map (F ∘ σ.symm) ++ S.map (F ∘ σ.symm) = a ++ I := by
    calc
      _ = (P++S).map (F ∘ σ.symm) := List.map_append.symm
      _ = (List.ofFn σ).map (F ∘ σ.symm) := by rw [hσ]
      _ = List.ofFn F := by
        rw [List.map_ofFn]
        congr 1
        funext j
        exact congrArg F (σ.symm_apply_apply j)
      _ = _ := hF
  exact List.append_inj h (by simp only [List.length_map,hP,ha])

theorem finiteHistoryCreatorPermutation_split {A : Type*} (n r : ℕ)
    (c : FinitePositionalContraction (n+r) (n+r))
    (hr : finitePositionalContractionOrder (n+r) (n+r) c = r)
    (a : Fin r → Fin d) (I : Fin n → Fin d) (f : Fin d → A) :
    let H := (f ∘ prependModeIndices n r a I) ∘ (finiteHistoryCreatorPermutation (n+r) (n+r) c).symm
    (finitePositionalHistoryLabels (n+r) (n+r) c).pairedCreators.map H = List.ofFn (f ∘ a) ∧
      (finitePositionalHistoryLabels (n+r) (n+r) c).creators.map H = List.ofFn (f ∘ I) := by
  exact ccrSlotPermutation_split _ _ _ (ccrSlotPermutation_ofFn _ _)
    ((finitePositionalHistoryLabels_paired_lengths (n+r) (n+r) c).2.trans hr)
    _ _ _ (List.length_ofFn) (prependModeIndices_map_ofFn n r a I f)

theorem finiteHistoryAnnihilatorPermutation_split {A : Type*} (n r : ℕ)
    (c : FinitePositionalContraction (n+r) (n+r))
    (hr : finitePositionalContractionOrder (n+r) (n+r) c = r)
    (a : Fin r → Fin d) (I : Fin n → Fin d) (f : Fin d → A) :
    let H := (f ∘ prependModeIndices n r a I) ∘ (finiteHistoryAnnihilatorPermutation (n+r) (n+r) c).symm
    (finitePositionalHistoryLabels (n+r) (n+r) c).pairedAnnihilators.map H = List.ofFn (f ∘ a) ∧
      (finitePositionalHistoryLabels (n+r) (n+r) c).annihilators.map H = List.ofFn (f ∘ I) := by
  exact ccrSlotPermutation_split _ _ _ (ccrSlotPermutation_ofFn _ _)
    ((finitePositionalHistoryLabels_paired_lengths (n+r) (n+r) c).1.trans hr)
    _ _ _ (List.length_ofFn) (prependModeIndices_map_ofFn n r a I f)

variable {J : Type*}

/-- Exact original-mode term, expressed using the fixed history slot lists. -/
def finiteModeHistoryLabelTerm (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (c : FinitePositionalContraction k k)
    (I K : Fin k → Fin d) : Module.End ℂ (finiteSectorDomain Sector) :=
  let h := finitePositionalHistoryLabels k k c
  let f := fun j => b (Sum.inl (K j))
  let g := fun j => b (Sum.inl (I j))
  retainedTensorMatrix b k B I K •
    ((List.zipWith (fun x y : OneBoson => ⟪x,y⟫_ℂ) (h.pairedAnnihilators.map f) (h.pairedCreators.map g)).prod •
      (finiteParticleCreationWord (h.creators.map g) * finiteParticleAnnihilationWord (h.annihilators.map f)))

theorem finiteModePositionalContraction_eq_label_sum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (c : FinitePositionalContraction k k) :
    finiteModePositionalContraction b k B c = ∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d,
      finiteModeHistoryLabelTerm b k B c I K := by
  unfold finiteModePositionalContraction
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro K hK
  let f := fun j => b (Sum.inl (K j))
  let g := fun j => b (Sum.inl (I j))
  let c' := (finiteTupleContractionPositionEquiv k k f g).symm c
  have hn := finiteWordContractionLabels_native (List.ofFn f) (List.ofFn g) c'
  have hw := finiteWordContractionLabels_native_weight (List.ofFn f) (List.ofFn g) c'
  have he := finiteTupleContractionLabels_native k k c f g
  change retainedTensorMatrix b k B I K •
    (finiteWordContractionWeight (List.ofFn f) (List.ofFn g) c' •
      (finiteParticleCreationWord (finiteWordContractionCreators (List.ofFn f) (List.ofFn g) c') *
        finiteParticleAnnihilationWord (finiteWordContractionAnnihilators (List.ofFn f) (List.ofFn g) c'))) = _
  rw [hw,←hn.1,←hn.2,he]
  rfl

end Spatial.Analysis

end
end
