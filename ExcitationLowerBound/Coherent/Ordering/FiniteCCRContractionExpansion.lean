import ExcitationLowerBound.Coherent.Ordering.GroupedWickOrdering

/-!
# Finite CCRContraction Expansion
-/

section

/-! Permutation invariance of the native words used in symmetric CCR grouping.
Only the already proved same-type commutators are used. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

/-- All permutations of an original creator list give the same native word. -/
theorem finiteParticleCreationWord_perm {fs gs : List OneBoson} (h : fs.Perm gs) :
    finiteParticleCreationWord fs = finiteParticleCreationWord gs := by
  induction h with
  | nil => rfl
  | cons f h ih => simp only [finiteParticleCreationWord,ih]
  | swap f g fs =>
    simp only [finiteParticleCreationWord]
    rw [←mul_assoc,show finiteParticleCreation g * finiteParticleCreation f =
      finiteParticleCreation f * finiteParticleCreation g from finiteParticle_creation_commutation g f,
      mul_assoc]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The source reversed annihilator order is also invariant under permutation. -/
theorem finiteParticleAnnihilationWord_perm {fs gs : List OneBoson} (h : fs.Perm gs) :
    finiteParticleAnnihilationWord fs = finiteParticleAnnihilationWord gs := by
  induction h with
  | nil => rfl
  | cons f h ih => simp only [finiteParticleAnnihilationWord,ih]
  | swap f g fs =>
    simp only [finiteParticleAnnihilationWord]
    rw [mul_assoc,show finiteParticleAnnihilation f * finiteParticleAnnihilation g =
      finiteParticleAnnihilation g * finiteParticleAnnihilation f from finiteParticle_annihilation_commutation f g,
      ←mul_assoc]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Literal slot permutations preserve the native creator word. -/
theorem finiteParticleCreationWord_ofFn_permutation (k : ℕ) (f : Fin k → OneBoson)
    (σ : Equiv.Perm (Fin k)) :
    finiteParticleCreationWord (List.ofFn (f ∘ σ)) = finiteParticleCreationWord (List.ofFn f) :=
  finiteParticleCreationWord_perm (σ.ofFn_comp_perm f)

/-- Literal slot permutations preserve the native reversed annihilator word. -/
theorem finiteParticleAnnihilationWord_ofFn_permutation (k : ℕ) (f : Fin k → OneBoson)
    (σ : Equiv.Perm (Fin k)) :
    finiteParticleAnnihilationWord (List.ofFn (f ∘ σ)) = finiteParticleAnnihilationWord (List.ofFn f) :=
  finiteParticleAnnihilationWord_perm (σ.ofFn_comp_perm f)

variable {J : Type*} {d : ℕ}

/-- Extract the traced prefix from the original degree k+r tuple. -/
def tracedModeIndices (k : ℕ) : (r : ℕ) → (Fin (k+r) → Fin d) → (Fin r → Fin d)
  | 0, _ => Fin.elim0
  | r+1, F => Fin.cons (F 0) (tracedModeIndices k r (fun j => F j.succ))

/-- Extract the remaining original tuple after the traced prefix. -/
def remainingModeIndices (k : ℕ) : (r : ℕ) → (Fin (k+r) → Fin d) → (Fin k → Fin d)
  | 0, F => F
  | r+1, F => remainingModeIndices k r (fun j => F j.succ)

theorem tracedModeIndices_prepend (k r : ℕ) (a : Fin r → Fin d) (I : Fin k → Fin d) :
    tracedModeIndices k r (prependModeIndices k r a I) = a := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    simp only [tracedModeIndices,prependModeIndices,Fin.cons_zero,Fin.cons_succ,ih]
    exact Fin.cons_self_tail a

theorem remainingModeIndices_prepend (k r : ℕ) (a : Fin r → Fin d) (I : Fin k → Fin d) :
    remainingModeIndices k r (prependModeIndices k r a I) = I := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [remainingModeIndices,prependModeIndices,Fin.cons_succ,ih]

theorem prependModeIndices_split (k r : ℕ) (F : Fin (k+r) → Fin d) :
    prependModeIndices k r (tracedModeIndices k r F) (remainingModeIndices k r F) = F := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [prependModeIndices,tracedModeIndices,remainingModeIndices,Fin.cons_zero,Fin.cons_succ,ih]
    exact Fin.cons_self_tail F

/-- Exact finite reindexing into traced and uncontracted slots. The order is
that of the original raw insertions; no tensor identification is assumed. -/
def prependModeEquiv (k r : ℕ) :
    ((Fin r → Fin d) × (Fin k → Fin d)) ≃ (Fin (k+r) → Fin d) where
  toFun p := prependModeIndices k r p.1 p.2
  invFun F := (tracedModeIndices k r F,remainingModeIndices k r F)
  left_inv p := Prod.ext (tracedModeIndices_prepend k r p.1 p.2)
    (remainingModeIndices_prepend k r p.1 p.2)
  right_inv := prependModeIndices_split k r

/-- Every simultaneous slot reindexing of a canonical contraction has the
same actual partial-trace matrix coefficient, by the source two-group symmetry. -/
theorem retainedTensorMatrix_contraction_permutation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r))
    (hleft : ∀ (σ : Equiv.Perm (Fin (k+r))) v, permutationL2 (k+r) σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin (k+r))) v, B (permutationL2 (k+r) σ v) = B v)
    (I K : Fin k → Fin d) (σ τ : Equiv.Perm (Fin (k+r))) :
    (∑ a : Fin r → Fin d, retainedTensorMatrix b (k+r) B
      ((prependModeIndices k r a I) ∘ σ) ((prependModeIndices k r a K) ∘ τ)) =
      retainedTensorMatrix b k (retainedConfigurationPartialTrace b k r B) I K := by
  simp_rw [retainedTensorMatrix_permutation b (k+r) B hleft hright]
  exact (retainedTensorMatrix_partialTrace b k r B I K).symm

/-- A canonical r-contraction is exactly the source alpha^{-2r} Wick
expression of the original partial trace, with no symmetry assumption needed. -/
theorem finiteModeCanonicalContraction_eq_partialTraceWick
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k r : ℕ)
    (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r)) :
    ((α:ℂ)⁻¹)^(2*(k+r)) •
      (∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d, ∑ a : Fin r → Fin d,
        retainedTensorMatrix b (k+r) B (prependModeIndices k r a I) (prependModeIndices k r a K) •
          (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) *
            finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j)))))) =
      ((α:ℂ)⁻¹)^(2*r) • finiteModeWickExpression b α k
        (retainedConfigurationPartialTrace b k r B) := by
  unfold finiteModeWickExpression
  simp_rw [retainedTensorMatrix_partialTrace,Finset.sum_smul]
  rw [smul_smul,←pow_add]
  rw [show 2*r+2*k = 2*(k+r) by omega]

/-- Reindexing either original slot group and either remaining native word
leaves a contraction equal to the same actual partial-trace Wick expression.
These are individual summands of the contraction expansion. -/
theorem finiteModePermutedContraction_eq_partialTraceWick
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k r : ℕ)
    (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r))
    (hleft : ∀ (σ : Equiv.Perm (Fin (k+r))) v, permutationL2 (k+r) σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin (k+r))) v, B (permutationL2 (k+r) σ v) = B v)
    (σ τ : Equiv.Perm (Fin (k+r))) (σ' τ' : Equiv.Perm (Fin k)) :
    ((α:ℂ)⁻¹)^(2*(k+r)) •
      (∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d, ∑ a : Fin r → Fin d,
        retainedTensorMatrix b (k+r) B
          ((prependModeIndices k r a I) ∘ σ) ((prependModeIndices k r a K) ∘ τ) •
          (finiteParticleCreationWord (List.ofFn ((fun j => b (Sum.inl (I j))) ∘ σ')) *
            finiteParticleAnnihilationWord (List.ofFn ((fun j => b (Sum.inl (K j))) ∘ τ')))) =
      ((α:ℂ)⁻¹)^(2*r) • finiteModeWickExpression b α k
        (retainedConfigurationPartialTrace b k r B) := by
  simp_rw [retainedTensorMatrix_permutation b (k+r) B hleft hright,
    finiteParticleCreationWord_ofFn_permutation,finiteParticleAnnihilationWord_ofFn_permutation]
  exact finiteModeCanonicalContraction_eq_partialTraceWick b α k r B

end Spatial.Analysis

end
end

section

/-! Positional deletion in the original recursive CCR contraction expansion.
Repeated mode labels are allowed; the deleted object is a position. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

/-- After deleting an arbitrary creator position, the remaining list is
permutation equivalent to the original tuple with that coordinate removed. -/
theorem ofFn_eraseIdx_perm_removeNth {A : Type*} (k : ℕ) (f : Fin (k+1) → A)
    (i : Fin (k+1)) :
    ((List.ofFn f).eraseIdx i.val).Perm (List.ofFn (i.removeNth f)) := by
  have hp : (List.ofFn f).Perm (List.ofFn (Fin.cons (f i) (i.removeNth f))) := by
    rw [Fin.cons_removeNth_eq_comp_cycleRange_symm]
    exact (Equiv.Perm.ofFn_comp_perm i.cycleRange.symm f).symm
  have he : (List.ofFn f)[i.val]? = (List.ofFn (Fin.cons (f i) (i.removeNth f)))[0]? := by
    simp only [List.getElem?_ofFn,dite_eq_left i.isLt,dite_eq_left (Nat.zero_lt_succ k)]
    rfl
  have h := hp.eraseIdx_of_getElem?_eq he
  simpa only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.eraseIdx_cons_zero] using h

/-- Exact residual native creator word in a positional CCR contraction. -/
theorem finiteParticleCreationWord_eraseIdx (k : ℕ) (f : Fin (k+1) → OneBoson)
    (i : Fin (k+1)) :
    finiteParticleCreationWord ((List.ofFn f).eraseIdx i.val) =
      finiteParticleCreationWord (List.ofFn (i.removeNth f)) :=
  finiteParticleCreationWord_perm (ofFn_eraseIdx_perm_removeNth k f i)

/-- Exact residual native annihilator word; its reversed source order is
preserved by the verified same-type commutators. -/
theorem finiteParticleAnnihilationWord_eraseIdx (k : ℕ) (f : Fin (k+1) → OneBoson)
    (i : Fin (k+1)) :
    finiteParticleAnnihilationWord ((List.ofFn f).eraseIdx i.val) =
      finiteParticleAnnihilationWord (List.ofFn (i.removeNth f)) :=
  finiteParticleAnnihilationWord_perm (ofFn_eraseIdx_perm_removeNth k f i)

/-- The entire positional single-contraction branch, now in literal remaining
tuple coordinates. No choice is collapsed when mode labels coincide. -/
theorem finiteParticleSingleContractions_ofFn (f : OneBoson) (k : ℕ)
    (g : Fin (k+1) → OneBoson) :
    finiteParticleSingleContractions f (List.ofFn g) =
      ∑ i : Fin (k+1), ⟪f,g i⟫_ℂ •
        finiteParticleCreationWord (List.ofFn (i.removeNth g)) := by
  rw [finiteParticleSingleContractions_eq_sum]
  calc
    _ = ∑ i : Fin (k+1), ⟪f,g i⟫_ℂ •
        finiteParticleCreationWord ((List.ofFn g).eraseIdx i.val) := by
      let e : Fin (List.ofFn g).length ≃ Fin (k+1) := finCongr (List.length_ofFn (f := g))
      calc
        _ = ∑ i : Fin (List.ofFn g).length, ⟪f,g (e i)⟫_ℂ •
            finiteParticleCreationWord ((List.ofFn g).eraseIdx (e i).val) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [List.get_ofFn]
          rfl
        _ = _ := e.sum_comp (fun i : Fin (k+1) => ⟪f,g i⟫_ℂ •
          finiteParticleCreationWord ((List.ofFn g).eraseIdx i.val))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [finiteParticleCreationWord_eraseIdx]

/-- One original CCR step in tuple coordinates: the uncontracted branch plus
all original positional contractions, in the exact native endomorphism ring. -/
theorem finiteParticle_annihilation_creationTuple (f : OneBoson) (k : ℕ)
    (g : Fin (k+1) → OneBoson) :
    finiteParticleAnnihilation f * finiteParticleCreationWord (List.ofFn g) =
      finiteParticleCreationWord (List.ofFn g) * finiteParticleAnnihilation f +
        ∑ i : Fin (k+1), ⟪f,g i⟫_ℂ •
          finiteParticleCreationWord (List.ofFn (i.removeNth g)) := by
  rw [finiteParticle_annihilation_creationWord,finiteParticleSingleContractions_ofFn]

end Spatial.Analysis

end
end

section

/-! Explicit finite positional contraction histories for the original native
CCR recursion. These are finite combinatorial indices, not a new Fock carrier.
The indices record the positions paired in each contraction. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

/-- Each annihilator is uncontracted, or contracts with one remaining creator
POSITION. Removing that position prevents it from being contracted again. -/
@[reducible] def FiniteWordContraction : List OneBoson → List OneBoson → Type
  | [], _ => PUnit
  | _::fs, gs => FiniteWordContraction fs gs ⊕
      (Σ i : Fin gs.length, FiniteWordContraction fs (gs.eraseIdx i.val))

@[instance_reducible] def finiteWordContractionFintype : (fs gs : List OneBoson) → Fintype (FiniteWordContraction fs gs)
  | [], _ => inferInstanceAs (Fintype PUnit)
  | _::fs, gs => by
    letI := finiteWordContractionFintype fs gs
    letI (i : Fin gs.length) := finiteWordContractionFintype fs (gs.eraseIdx i.val)
    change Fintype (FiniteWordContraction fs gs ⊕
      (Σ i : Fin gs.length, FiniteWordContraction fs (gs.eraseIdx i.val)))
    infer_instance

instance (fs gs : List OneBoson) : Fintype (FiniteWordContraction fs gs) :=
  finiteWordContractionFintype fs gs

/-- Literal endomorphism contributed by a complete positional history. -/
def finiteWordContractionTerm : (fs gs : List OneBoson) → FiniteWordContraction fs gs →
    Module.End ℂ (finiteSectorDomain Sector)
  | [], gs, _ => finiteParticleCreationWord gs
  | f::fs, gs, Sum.inl c => finiteWordContractionTerm fs gs c * finiteParticleAnnihilation f
  | f::fs, gs, Sum.inr ⟨i,c⟩ => ⟪f,gs.get i⟫_ℂ •
      finiteWordContractionTerm fs (gs.eraseIdx i.val) c

/-- The original full recursive CCR expression is exactly the sum of all
positional histories, including contractions between repeated mode labels. -/
theorem finiteParticleNormalOrdering_eq_sum_contractions (fs gs : List OneBoson) :
    finiteParticleNormalOrdering fs gs =
      ∑ c : FiniteWordContraction fs gs, finiteWordContractionTerm fs gs c := by
  induction fs generalizing gs with
  | nil => simp [FiniteWordContraction,finiteWordContractionTerm,finiteParticleNormalOrdering]
  | cons f fs ih =>
    change finiteParticleNormalOrdering (f::fs) gs =
      ∑ c : FiniteWordContraction fs gs ⊕
        (Σ i : Fin gs.length, FiniteWordContraction fs (gs.eraseIdx i.val)),
        finiteWordContractionTerm (f::fs) gs c
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    simp only [finiteWordContractionTerm,←Finset.sum_mul,←Finset.smul_sum,←ih]
    rfl

/-- The number of actual contracted pairs in a positional history. -/
@[reducible] def finiteWordContractionOrder : (fs gs : List OneBoson) → FiniteWordContraction fs gs → ℕ
  | [], _, _ => 0
  | _::fs, gs, Sum.inl c => finiteWordContractionOrder fs gs c
  | _::fs, gs, Sum.inr ⟨i,c⟩ => finiteWordContractionOrder fs (gs.eraseIdx i.val) c + 1

/-- Product of the original mode inner products, one per contracted pair. -/
def finiteWordContractionWeight : (fs gs : List OneBoson) → FiniteWordContraction fs gs → ℂ
  | [], _, _ => 1
  | _::fs, gs, Sum.inl c => finiteWordContractionWeight fs gs c
  | f::fs, gs, Sum.inr ⟨i,c⟩ => ⟪f,gs.get i⟫_ℂ *
      finiteWordContractionWeight fs (gs.eraseIdx i.val) c

def finiteWordContractionCreators : (fs gs : List OneBoson) → FiniteWordContraction fs gs → List OneBoson
  | [], gs, _ => gs
  | _::fs, gs, Sum.inl c => finiteWordContractionCreators fs gs c
  | _::fs, gs, Sum.inr ⟨i,c⟩ => finiteWordContractionCreators fs (gs.eraseIdx i.val) c

def finiteWordContractionAnnihilators : (fs gs : List OneBoson) → FiniteWordContraction fs gs → List OneBoson
  | [], _, _ => []
  | f::fs, gs, Sum.inl c => f :: finiteWordContractionAnnihilators fs gs c
  | _::fs, gs, Sum.inr ⟨i,c⟩ => finiteWordContractionAnnihilators fs (gs.eraseIdx i.val) c

/-- Every leaf is a product of contraction scalars times one native normal
word, with the original reversed annihilator order. -/
theorem finiteWordContractionTerm_eq_normal (fs gs : List OneBoson)
    (c : FiniteWordContraction fs gs) :
    finiteWordContractionTerm fs gs c = finiteWordContractionWeight fs gs c •
      (finiteParticleCreationWord (finiteWordContractionCreators fs gs c) *
        finiteParticleAnnihilationWord (finiteWordContractionAnnihilators fs gs c)) := by
  induction fs generalizing gs with
  | nil => simp [finiteWordContractionTerm,finiteWordContractionWeight,
      finiteWordContractionCreators,finiteWordContractionAnnihilators,finiteParticleAnnihilationWord]
  | cons f fs ih =>
    cases c with
    | inl c =>
      simp only [finiteWordContractionTerm,finiteWordContractionWeight,
        finiteWordContractionCreators,finiteWordContractionAnnihilators,finiteParticleAnnihilationWord]
      rw [ih,smul_mul_assoc,mul_assoc]
    | inr p =>
      obtain ⟨i,c⟩ := p
      simp only [finiteWordContractionTerm,finiteWordContractionWeight,
        finiteWordContractionCreators,finiteWordContractionAnnihilators]
      rw [ih,smul_smul]

/-- Each contracted pair removes exactly one original creator position. -/
theorem finiteWordContractionCreators_length (fs gs : List OneBoson)
    (c : FiniteWordContraction fs gs) :
    (finiteWordContractionCreators fs gs c).length + finiteWordContractionOrder fs gs c = gs.length := by
  induction fs generalizing gs with
  | nil => simp [finiteWordContractionCreators,finiteWordContractionOrder]
  | cons f fs ih =>
    cases c with
    | inl c => exact ih gs c
    | inr p =>
      obtain ⟨i,c⟩ := p
      have hc := ih (gs.eraseIdx i.val) c
      have he := List.length_eraseIdx_add_one i.isLt
      simp only [finiteWordContractionCreators,finiteWordContractionOrder]
      omega

/-- The same count removes exactly one original annihilator per pair. -/
theorem finiteWordContractionAnnihilators_length (fs gs : List OneBoson)
    (c : FiniteWordContraction fs gs) :
    (finiteWordContractionAnnihilators fs gs c).length + finiteWordContractionOrder fs gs c = fs.length := by
  induction fs generalizing gs with
  | nil => simp [finiteWordContractionAnnihilators,finiteWordContractionOrder]
  | cons f fs ih =>
    cases c with
    | inl c =>
      have hc := ih gs c
      simp only [finiteWordContractionAnnihilators,finiteWordContractionOrder,List.length_cons]
      omega
    | inr p =>
      obtain ⟨i,c⟩ := p
      have hc := ih (gs.eraseIdx i.val) c
      simp only [finiteWordContractionAnnihilators,finiteWordContractionOrder,List.length_cons]
      omega

/-- The source annihilator/creator product has this explicit finite normal
word expansion on the invariant original finite-particle domain. -/
theorem finiteParticle_word_eq_sum_contractions (fs gs : List OneBoson) :
    finiteParticleAnnihilationWord fs * finiteParticleCreationWord gs =
      ∑ c : FiniteWordContraction fs gs, finiteWordContractionWeight fs gs c •
        (finiteParticleCreationWord (finiteWordContractionCreators fs gs c) *
          finiteParticleAnnihilationWord (finiteWordContractionAnnihilators fs gs c)) := by
  rw [finiteParticle_normal_ordering,finiteParticleNormalOrdering_eq_sum_contractions]
  apply Finset.sum_congr rfl
  intro c hc
  exact finiteWordContractionTerm_eq_normal fs gs c

/-- Exact source multiplicity of the explicit positional histories at each
contraction order; repeated labels do not change this position count. -/
theorem finiteWordContraction_count_order (fs gs : List OneBoson) (r : ℕ) :
    (∑ c : FiniteWordContraction fs gs,
      if finiteWordContractionOrder fs gs c = r then (1:ℕ) else 0) =
      fs.length.choose r * gs.length.choose r * r.factorial := by
  induction fs generalizing gs r with
  | nil =>
    cases r <;> simp [FiniteWordContraction,finiteWordContractionOrder]
  | cons f fs ih =>
    cases gs with
    | nil =>
      change (∑ c : FiniteWordContraction fs [] ⊕
        (Σ i : Fin 0, FiniteWordContraction fs ([].eraseIdx i.val)),
        if finiteWordContractionOrder (f::fs) [] c = r then (1:ℕ) else 0) = _
      rw [Fintype.sum_sum_type,Fintype.sum_sigma]
      simp only [finiteWordContractionOrder,Fin.sum_univ_zero,add_zero]
      rw [ih]
      cases r <;> simp
    | cons g gs =>
      change (∑ c : FiniteWordContraction fs (g::gs) ⊕
        (Σ i : Fin (g::gs).length, FiniteWordContraction fs ((g::gs).eraseIdx i.val)),
        if finiteWordContractionOrder (f::fs) (g::gs) c = r then (1:ℕ) else 0) = _
      rw [Fintype.sum_sum_type,Fintype.sum_sigma]
      cases r with
      | zero =>
        simp only [finiteWordContractionOrder,Nat.add_one_ne_zero,ite_false,Finset.sum_const_zero,add_zero]
        rw [ih]
        simp
      | succ r =>
        simp only [finiteWordContractionOrder,Nat.add_right_cancel_iff]
        rw [ih]
        have hrow (i : Fin (g::gs).length) :
            (∑ c : FiniteWordContraction fs ((g::gs).eraseIdx i.val),
              if finiteWordContractionOrder fs ((g::gs).eraseIdx i.val) c = r then (1:ℕ) else 0) =
              fs.length.choose r * gs.length.choose r * r.factorial := by
          rw [ih,List.length_eraseIdx_of_lt i.isLt,List.length_cons,Nat.add_sub_cancel]
        simp_rw [hrow]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,List.length_cons]
        exact (finiteContractionMultiplicity_recurrence fs.length gs.length r).symm

end Spatial.Analysis

end
end
