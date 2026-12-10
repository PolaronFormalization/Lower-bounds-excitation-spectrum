module

public import StrongCoupling.Fock.Occupation.Coefficients
public import MathPhys.QFT.Fock.SmearingContinuity

/-!
# From an occupation recurrence to a canonical transformation

Assume a unitary preserves the square-root number domain with a bounded
map on graph coordinates. A recurrence on its matrix elements implies
the annihilation identity on that entire domain.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Fock

variable {J : Type*} (b : HilbertBasis J ℂ OneParticleSpace)

theorem annihilationMap_occupation (m : J →₀ ℕ) (j : J) :
    numberEnergy.annihilationMap (b j) (occupationNumberGraphVector b m) =
      (Real.sqrt (m j : ℝ) : ℂ) • occupationFockVector b (m - Finsupp.single j 1) := by
  let u := numberInput (occupationNumberGraphVector b m)
  have h := occupationFock_annihilation_graph b m j
  have he : u.val = occupationFockVector b m := numberEmbedding_occupationNumberGraphVector _ _
  have h' := (annihilation (b j)).mem_graph_snd_inj
    ((annihilation (b j)).mem_graph ⟨u.val, annihilation_mem_root (b j) u⟩) h he
  change annihilationOnRoot (b j) u = _
  rw [show annihilationOnRoot (b j) u = _ from h']
  split
  · rename_i hj
    simp [hj]
  · rfl

theorem creationMap_occupation (m : J →₀ ℕ) (j : J) :
    numberEnergy.creationMap (b j) (occupationNumberGraphVector b m) =
      (Real.sqrt (m j + 1 : ℝ) : ℂ) • occupationFockVector b (m + Finsupp.single j 1) := by
  let u := numberInput (occupationNumberGraphVector b m)
  have he : u.val = occupationFockVector b m := numberEmbedding_occupationNumberGraphVector _ _
  have h := (creation (b j)).mem_graph_snd_inj
    ((creation (b j)).mem_graph ⟨u.val, creation_mem_root (b j) u⟩)
    (occupationFock_creation_graph b m j) he
  push_cast at h
  exact h

def occupationEntry (U : Space ≃ₗᵢ[ℂ] Space) (m n : J →₀ ℕ) : ℂ :=
  (occupationFockHilbertBasis b).repr (U (occupationFockHilbertBasis b m)) n

def ModeRecurrence (U : Space ≃ₗᵢ[ℂ] Space) (j : J) (a c : ℝ) : Prop :=
  ∀ m n : J →₀ ℕ, (Real.sqrt (n j + 1 : ℝ) : ℂ) *
    occupationEntry b U m (n + Finsupp.single j 1) =
      (a : ℂ) * (Real.sqrt (m j : ℝ) : ℂ) * occupationEntry b U (m - Finsupp.single j 1) n +
      (c : ℂ) * (Real.sqrt (m j + 1 : ℝ) : ℂ) * occupationEntry b U (m + Finsupp.single j 1) n

theorem annihilation_of_recurrence (U : Space ≃ₗᵢ[ℂ] Space) (V : Space →L[ℂ] Space)
    (hV : ∀ u, numberEmbedding (V u) = U (numberEmbedding u))
    (j : J) (a c : ℝ) (h : ModeRecurrence b U j a c) (u : Space) :
    numberEnergy.annihilationMap (b j) (V u) = U
      ((a : ℂ) • numberEnergy.annihilationMap (b j) u +
       (c : ℂ) • numberEnergy.creationMap (b j) u) := by
  let L := (numberEnergy.annihilationMap (b j)).comp V
  let R := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((a : ℂ) • numberEnergy.annihilationMap (b j) + (c : ℂ) • numberEnergy.creationMap (b j))
  have hs : Set.EqOn L.toLinearMap R.toLinearMap (Set.range (occupationNumberGraphVector b)) := by
    rintro _ ⟨m, rfl⟩
    let x := occupationNumberGraphVector b m
    change annihilationOnRoot (b j) (numberInput (V x)) =
      U ((a : ℂ) • numberEnergy.annihilationMap (b j) (occupationNumberGraphVector b m) +
        (c : ℂ) • numberEnergy.creationMap (b j) (occupationNumberGraphVector b m))
    rw [annihilationMap_occupation, creationMap_occupation]
    apply (occupationFockHilbertBasis b).repr.injective
    apply lp.ext
    funext n
    have hx : (numberInput (V x)).val = U (occupationFockVector b m) :=
      (hV x).trans (congrArg U (numberEmbedding_occupationNumberGraphVector b m))
    rw [occupation_annihilation_number_coefficient, hx]
    simpa only [occupationEntry, occupationFockHilbertBasis_apply, map_add, map_smul,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc] using h m n
  exact ((LinearMap.eqOn_span' hs).closure L.continuous R.continuous)
    ((occupationNumberGraph_span_dense b) u)

/-- Antilinearity in the smearing function and continuity extend the
canonical relation from a Hilbert basis to every mode. -/
theorem annihilation_of_basis (U : Space ≃ₗᵢ[ℂ] Space) (V : Space →L[ℂ] Space)
    (A : OneParticleSpace →L[ℂ] OneParticleSpace)
    (B : OneParticleSpace →L⋆[ℂ] OneParticleSpace)
    (h : ∀ j u, numberEnergy.annihilationMap (b j) (V u) =
      U (numberEnergy.annihilationMap (A (b j)) u + numberEnergy.creationMap (B (b j)) u))
    (f : OneParticleSpace) (u : Space) :
    numberEnergy.annihilationMap f (V u) =
      U (numberEnergy.annihilationMap (A f) u + numberEnergy.creationMap (B f) u) := by
  let L : OneParticleSpace → Space := fun g => numberEnergy.annihilationMap g (V u)
  let R : OneParticleSpace → Space := fun g =>
    U (numberEnergy.annihilationMap (A g) u + numberEnergy.creationMap (B g) u)
  have ha := numberEnergy.annihilationMap_coefficient_lipschitz.continuous
  have hc := numberEnergy.creationMap_coefficient_lipschitz.continuous
  have hL : Continuous L := ha.clm_apply continuous_const
  have hR : Continuous R := U.continuous.comp
    (((ha.comp A.continuous).clm_apply continuous_const).add
      ((hc.comp B.continuous).clm_apply continuous_const))
  have hs : Set.EqOn L R (Submodule.span ℂ (Set.range b) : Set OneParticleSpace) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨j, rfl⟩ := hg; exact h j u
    | zero => simp only [L, R, map_zero, KineticEnergy.annihilationMap_zero, KineticEnergy.creationMap_zero, zero_apply, add_zero]
    | add g k _ _ ih ik =>
      simp only [L, R, map_add, KineticEnergy.annihilationMap_add, KineticEnergy.creationMap_add,
        add_apply] at ih ik ⊢
      rw [ih, ik]
      abel
    | smul c g _ ih =>
      change annihilationOnRoot g (numberInput (V u)) =
        U (annihilationOnRoot (A g) (numberInput u) + creationOnRoot (B g) (numberInput u)) at ih
      change annihilationOnRoot (c • g) (numberInput (V u)) =
        U (annihilationOnRoot (A (c • g)) (numberInput u) + creationOnRoot (B (c • g)) (numberInput u))
      rw [annihilationOnRoot_smul, LinearMap.smul_apply, ih, map_smul, map_smulₛₗ,
        annihilationOnRoot_smul, creationOnRoot_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, ← smul_add, map_smul]
  apply hs.closure hL hR
  change f ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure
  rw [b.dense_span]
  trivial

end Fock

end
