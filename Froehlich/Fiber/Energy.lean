module

public import Froehlich.Fiber.Weights
public import MathPhys.QFT.Fock.Multiplier
public import MathPhys.Analysis.Spaces.WeightedSubspace
public import MathPhys.Analysis.Operators.DiagonalMap
public import MathPhys.Analysis.Forms.EnergyForm

/-!
# The complete fiber energy space

At momentum `P`, normalized energy coordinates are a copy of Fock space.
The physical embedding multiplies the `n`-particle representative by
`(1 + ‖Σkᵢ - P‖² + n)⁻¹ᐟ²`. It is injective, contractive, and dense.
The free form is the coordinate inner product minus the physical inner
product, so its shifted norm is exactly the complete coordinate norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Froehlich.Fiber

/-- The reciprocal of the free energy weight. -/
def reciprocalWeight (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℂ :=
  (((energyWeight P n k)⁻¹ : ℝ) : ℂ)

theorem reciprocalWeight_measurable (P : Fock.Momentum) (n : ℕ) :
    Measurable (reciprocalWeight P n) :=
  Complex.continuous_ofReal.measurable.comp (energyWeight_measurable P n).inv

theorem reciprocalWeight_bound (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    ‖reciprocalWeight P n k‖ ≤ 1 := by
  rw [reciprocalWeight, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_energyWeight P n k)))]
  exact inv_le_one_of_one_le₀ (one_le_energyWeight P n k)

theorem reciprocalWeight_permutation (P : Fock.Momentum) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Fock.Configuration n) :
    reciprocalWeight P n (fun i => k (τ i)) = reciprocalWeight P n k := by
  simp only [reciprocalWeight, energyWeight_permutation]

/-- The reciprocal energy multiplier on one particle sector. -/
def sectorEnergyEmbedding (P : Fock.Momentum) (n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  Fock.sectorMultiplier n (reciprocalWeight P n) (reciprocalWeight_measurable P n)
    (reciprocalWeight_permutation P n) (reciprocalWeight_bound P n)

theorem sectorEnergyEmbedding_norm (P : Fock.Momentum) (n : ℕ) :
    ‖sectorEnergyEmbedding P n‖ ≤ 1 :=
  Fock.sectorMultiplier_opNorm_le n _ _ _ zero_le_one _

theorem sectorEnergyEmbedding_ae (P : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) :
    (fun k => reciprocalWeight P n k • Fock.sectorEmbedding n u k) =ᵐ[Fock.sectorMeasure n]
      Fock.sectorEmbedding n (sectorEnergyEmbedding P n u) :=
  Fock.sectorMultiplier_ae n _ _ _ _ u

theorem sectorEnergyEmbedding_weighted_ae (P : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) :
    (fun k => (energyWeight P n k : ℂ) •
      Fock.sectorEmbedding n (sectorEnergyEmbedding P n u) k) =ᵐ[Fock.sectorMeasure n]
      Fock.sectorEmbedding n u := by
  filter_upwards [sectorEnergyEmbedding_ae P n u] with k hk
  rw [← hk, smul_smul]
  have hn : energyWeight P n k ≠ 0 := ne_of_gt (zero_lt_one.trans_le (one_le_energyWeight P n k))
  simp [reciprocalWeight, hn]

theorem sectorEnergyEmbedding_injective (P : Fock.Momentum) (n : ℕ) :
    Function.Injective (sectorEnergyEmbedding P n) := by
  intro u v huv
  apply (Fock.sectorEmbedding n).injective
  apply Lp.ext
  filter_upwards [sectorEnergyEmbedding_weighted_ae P n u,
    sectorEnergyEmbedding_weighted_ae P n v] with k hu hv
  rw [← hu, ← hv, huv]

theorem energyWeight_invariant (P : Fock.Momentum) (n : ℕ) :
    MathPhys.L2.MultiplierInvariant (Fock.symmetricSector n) (energyWeight_measurable P n) :=
  Fock.symmetricWeight_invariant n (energyWeight_measurable P n) (energyWeight_permutation P n)

theorem sectorEnergyEmbedding_dense (P : Fock.Momentum) (n : ℕ) :
    DenseRange (sectorEnergyEmbedding P n) := by
  cases n with
  | zero =>
    apply Function.Surjective.denseRange
    intro u
    let c : ℂ := reciprocalWeight P 0 (fun i => Fin.elim0 i)
    have hc : c ≠ 0 := by
      dsimp [c, reciprocalWeight]
      exact_mod_cast inv_ne_zero
        (ne_of_gt (zero_lt_one.trans_le (one_le_energyWeight P 0 (fun i => Fin.elim0 i))))
    refine ⟨c⁻¹ • u, ?_⟩
    change c • (c⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  | succ n =>
    have he : sectorEnergyEmbedding P (n + 1) =
        (energyWeight_invariant P (n + 1)).reciprocal (one_le_energyWeight P (n + 1)) := by
      ext u
      apply Subtype.ext
      apply Lp.ext
      exact (sectorEnergyEmbedding_ae P (n + 1) u).symm.trans
        ((energyWeight_invariant P (n + 1)).reciprocal_ae
          (one_le_energyWeight P (n + 1)) u)
    rw [he]
    exact (energyWeight_invariant P (n + 1)).reciprocal_dense (one_le_energyWeight P (n + 1))

/-- Complete normalized energy coordinates; the ambient norm is used only after embedding. -/
def EnergySpace (_P : Fock.Momentum) : Type := Fock.Space

instance (P : Fock.Momentum) : NormedAddCommGroup (EnergySpace P) :=
  inferInstanceAs (NormedAddCommGroup Fock.Space)

instance (P : Fock.Momentum) : InnerProductSpace ℂ (EnergySpace P) :=
  inferInstanceAs (InnerProductSpace ℂ Fock.Space)

instance (P : Fock.Momentum) : CompleteSpace (EnergySpace P) :=
  inferInstanceAs (CompleteSpace Fock.Space)

def energyCoordinates (P : Fock.Momentum) : EnergySpace P ≃ₗᵢ[ℂ] Fock.Space :=
  LinearIsometryEquiv.refl ℂ Fock.Space

/-- The physical inclusion of the complete energy domain. -/
def energyEmbedding (P : Fock.Momentum) : EnergySpace P →L[ℂ] Fock.Space :=
  (lp.diagonalMap (sectorEnergyEmbedding P) zero_le_one (sectorEnergyEmbedding_norm P)).comp
    (energyCoordinates P).toLinearIsometry.toContinuousLinearMap

@[simp] theorem energyEmbedding_apply (P : Fock.Momentum) (u : EnergySpace P) (n : ℕ) :
    energyEmbedding P u n = sectorEnergyEmbedding P n (energyCoordinates P u n) := rfl

theorem energyEmbedding_norm_le (P : Fock.Momentum) (u : EnergySpace P) :
    ‖energyEmbedding P u‖ ≤ ‖u‖ := by
  have h := lp.diagonalMap_norm_le (sectorEnergyEmbedding P) zero_le_one
    (sectorEnergyEmbedding_norm P) (energyCoordinates P u)
  change ‖lp.diagonalMap (sectorEnergyEmbedding P) zero_le_one
    (sectorEnergyEmbedding_norm P) (energyCoordinates P u)‖ ≤ ‖u‖
  exact h.trans_eq ((one_mul _).trans ((energyCoordinates P).norm_map u))

theorem energyEmbedding_injective (P : Fock.Momentum) : Function.Injective (energyEmbedding P) :=
  (lp.diagonalMap_injective _ zero_le_one (sectorEnergyEmbedding_norm P)
    (sectorEnergyEmbedding_injective P)).comp (energyCoordinates P).injective

theorem energyEmbedding_dense (P : Fock.Momentum) : DenseRange (energyEmbedding P) := by
  intro u
  have hd := lp.diagonalMap_denseRange _ zero_le_one (sectorEnergyEmbedding_norm P)
    (sectorEnergyEmbedding_dense P)
  have hr : Set.range (energyEmbedding P) =
      Set.range (lp.diagonalMap (sectorEnergyEmbedding P) zero_le_one (sectorEnergyEmbedding_norm P)) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨energyCoordinates P x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(energyCoordinates P).symm x, rfl⟩
  change u ∈ closure (Set.range (energyEmbedding P))
  rw [hr]
  exact hd u

/-- The free fiber form, with its complete energy norm. -/
def freeForm (P : Fock.Momentum) : MathPhys.Form (EnergySpace P) :=
  innerₛₗ ℂ - MathPhys.Form.pullbackInner (energyEmbedding P)

@[simp] theorem freeForm_apply (P : Fock.Momentum) (u v : EnergySpace P) :
    freeForm P u v = ⟪u, v⟫_ℂ - ⟪energyEmbedding P u, energyEmbedding P v⟫_ℂ := rfl

theorem freeForm_hermitian (P : Fock.Momentum) : (freeForm P).IsHermitian := by
  intro u v
  simp only [freeForm_apply, star_sub, Complex.star_def, inner_conj_symm]

theorem freeForm_diagonal (P : Fock.Momentum) (u : EnergySpace P) :
    (freeForm P).diagonal u = ‖u‖ ^ 2 - ‖energyEmbedding P u‖ ^ 2 := by
  change (freeForm P u u).re = _
  rw [freeForm_apply, Complex.sub_re]
  have hu : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) u
  have hj : ‖energyEmbedding P u‖ ^ 2 =
      (⟪energyEmbedding P u, energyEmbedding P u⟫_ℂ).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (energyEmbedding P u)
  rw [← hu, ← hj]

/-- The actual closed nonnegative free form at momentum `P`. -/
def freeEnergyForm (P : Fock.Momentum) : MathPhys.EnergyForm (EnergySpace P) Fock.Space where
  embedding := energyEmbedding P
  embedding_injective := energyEmbedding_injective P
  embedding_dense := energyEmbedding_dense P
  form := freeForm P
  hermitian := freeForm_hermitian P
  nonnegative u := by
    rw [freeForm_diagonal]
    exact sub_nonneg.mpr (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
      (energyEmbedding_norm_le P u))
  norm_sq u := by rw [freeForm_diagonal]; ring

end Froehlich.Fiber
