module

public import MathPhys.QFT.Fock.Multiplier
public import MathPhys.QFT.Fock.Momentum
public import MathPhys.QFT.Fock.Basic
public import MathPhys.Analysis.Measure.MultiplierContinuity
public import MathPhys.Analysis.Spaces.HilbertSum

/-!
# Field translations

The unitary `translation x = exp(i x · Pf)` multiplies the `n`-particle
wave function by `exp(i x · Σ kᵢ)`. These unitaries form a strongly
continuous representation of translations. Strong continuity is proved
by dominated convergence; no operator-norm continuity is assumed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Fock

/-- The phase for translation of the field by `x`. -/
def translationPhase (x : Momentum) (n : ℕ) (k : Configuration n) : ℂ :=
  Complex.exp ((⟪x, sectorMomentum n k⟫_ℝ : ℂ) * Complex.I)

@[simp] theorem translationPhase_norm (x : Momentum) (n : ℕ) (k : Configuration n) :
    ‖translationPhase x n k‖ = 1 := by
  simp [translationPhase, Complex.norm_exp]

theorem translationPhase_measurable (x : Momentum) (n : ℕ) :
    Measurable (translationPhase x n) := by
  unfold translationPhase
  exact (show Continuous (fun p : Momentum => Complex.exp ((⟪x, p⟫_ℝ : ℂ) *
    Complex.I)) by fun_prop).measurable.comp (sectorMomentum_measurable n)

theorem translationPhase_continuous (n : ℕ) (k : Configuration n) :
    Continuous (fun x => translationPhase x n k) := by
  unfold translationPhase
  fun_prop

theorem translationPhase_add (x y : Momentum) (n : ℕ) (k : Configuration n) :
    translationPhase (x + y) n k = translationPhase x n k * translationPhase y n k := by
  simp only [translationPhase, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem translationPhase_zero (n : ℕ) (k : Configuration n) :
    translationPhase 0 n k = 1 := by simp [translationPhase]

theorem translationPhase_permutation (x : Momentum) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (k : Configuration n) :
    translationPhase x n (fun i => k (τ i)) = translationPhase x n k := by
  rw [translationPhase, sectorMomentum_permutation]
  rfl

/-- Field translation restricted to one particle sector. -/
def translationSector (x : Momentum) (n : ℕ) : Sector n →L[ℂ] Sector n :=
  sectorMultiplier n (translationPhase x n) (translationPhase_measurable x n)
    (translationPhase_permutation x n) (fun k => (translationPhase_norm x n k).le)

theorem translationSector_ae (x : Momentum) (n : ℕ) (u : Sector n) :
    (fun k => translationPhase x n k • sectorEmbedding n u k) =ᵐ[sectorMeasure n]
      sectorEmbedding n (translationSector x n u) :=
  sectorMultiplier_ae n _ _ _ _ u

@[simp] theorem translationSector_zero (n : ℕ) (u : Sector n) :
    translationSector 0 n u = u := by
  apply (sectorEmbedding n).injective
  apply Lp.ext
  filter_upwards [translationSector_ae 0 n u] with k hk
  simpa using hk.symm

theorem translationSector_add (x y : Momentum) (n : ℕ) (u : Sector n) :
    translationSector (x + y) n u = translationSector x n (translationSector y n u) := by
  apply (sectorEmbedding n).injective
  apply Lp.ext
  filter_upwards [translationSector_ae (x + y) n u,
    translationSector_ae x n (translationSector y n u), translationSector_ae y n u]
    with k hxy hx hy
  rw [← hxy, ← hx, ← hy, translationPhase_add, mul_smul]

@[simp] theorem translationSector_norm (x : Momentum) (n : ℕ) (u : Sector n) :
    ‖translationSector x n u‖ = ‖u‖ := by
  have hb (y : Momentum) (v : Sector n) : ‖translationSector y n v‖ ≤ ‖v‖ := by
    unfold translationSector
    simpa only [one_mul] using sectorMultiplier_norm_le n _ _ _
      (fun k => (translationPhase_norm y n k).le) v
  apply le_antisymm (hb x u)
  have h := hb (-x) (translationSector x n u)
  rw [← translationSector_add, neg_add_cancel, translationSector_zero] at h
  exact h

theorem translationSector_continuous (n : ℕ) (u : Sector n) :
    Continuous (fun x => translationSector x n u) := by
  apply (sectorEmbedding n).isometry.comp_continuous_iff.mp
  have he (x : Momentum) : sectorEmbedding n (translationSector x n u) =
      MathPhys.L2.boundedMultiplier (translationPhase x n)
        (translationPhase_measurable x n)
        (Eventually.of_forall (fun k => (translationPhase_norm x n k).le))
        (sectorEmbedding n u) := by
    apply Lp.ext
    exact (translationSector_ae x n u).symm.trans
      (MathPhys.L2.boundedMultiplier_ae _ _ _ _)
  simp_rw [Function.comp_def, he]
  exact MathPhys.L2.continuous_boundedMultiplier _ (translationPhase_measurable · n)
    (translationPhase_continuous n) zero_le_one
    (fun x k => (translationPhase_norm x n k).le) _

/-- The sectorwise translation map on Fock space. -/
def translationMap (x : Momentum) : Space →ₗ[ℂ] Space where
  toFun := fun u => ⟨fun n => translationSector x n (u n),
    (lp.memℓp u).mono' (fun n => (translationSector_norm x n (u n)).le)⟩
  map_add' := by
    intro u v
    apply lp.ext
    funext n
    exact map_add (translationSector x n) _ _
  map_smul' := by
    intro c u
    apply lp.ext
    funext n
    exact map_smul (translationSector x n) c (u n)

@[simp] theorem translationMap_apply (x : Momentum) (u : Space) (n : ℕ) :
    translationMap x u n = translationSector x n (u n) := rfl

@[simp] theorem translationMap_zero (u : Space) : translationMap 0 u = u := by
  apply lp.ext
  funext n
  exact translationSector_zero n (u n)

theorem translationMap_add (x y : Momentum) (u : Space) :
    translationMap (x + y) u = translationMap x (translationMap y u) := by
  apply lp.ext
  funext n
  exact translationSector_add x y n (u n)

/-- The strongly continuous unitary `exp(i x · Pf)`. -/
def translation (x : Momentum) : Space ≃ₗᵢ[ℂ] Space where
  toLinearEquiv :=
    { translationMap x with
      invFun := translationMap (-x)
      left_inv := fun u => by
        change translationMap (-x) (translationMap x u) = u
        rw [← translationMap_add, neg_add_cancel, translationMap_zero]
      right_inv := fun u => by
        change translationMap x (translationMap (-x) u) = u
        rw [← translationMap_add, add_neg_cancel, translationMap_zero] }
  norm_map' := by
    intro u
    change ‖translationMap x u‖ = ‖u‖
    apply le_antisymm <;> apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    · intro n
      exact (translationSector_norm x n (u n)).le
    · intro n
      exact (translationSector_norm x n (u n)).ge

@[simp] theorem translation_apply (x : Momentum) (u : Space) (n : ℕ) :
    translation x u n = translationSector x n (u n) := rfl

@[simp] theorem translation_zero (u : Space) : translation 0 u = u := translationMap_zero u

theorem translation_add (x y : Momentum) (u : Space) :
    translation (x + y) u = translation x (translation y u) := translationMap_add x y u

@[simp] theorem translation_symm (x : Momentum) : (translation x).symm = translation (-x) := by
  ext u n
  rfl

/-- Continuity is strong, with the input Fock vector fixed. -/
theorem translation_continuous (u : Space) : Continuous (fun x => translation x u) := by
  apply lp.continuous_of_dominated (b := fun n => ‖u n‖)
  · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp u).summable (show 0 < (2 : ENNReal).toReal by norm_num)
  · intro x n
    exact (translationSector_norm x n (u n)).le
  · intro n
    exact translationSector_continuous n (u n)

end Fock
