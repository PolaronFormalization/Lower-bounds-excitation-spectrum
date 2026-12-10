import StrongCoupling.Spatial.Fourier.Weights
import StrongCoupling.Spatial.Operators.Polarization

/-!
# Momentum Change
-/

section

/-! The first argument of every load and form
is conjugate-linear. No change of Hilbert norm is implicit in these maps. -/

noncomputable section
open scoped InnerProductSpace

namespace Spatial.Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Actual continuous conjugate-linear loads. -/
abbrev ConjugateLoad (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  V →L⋆[ℂ] ℂ

/-- Conjugating a load gives an ordinary linear functional, to which the
ordinary (conjugate-linear) Riesz equivalence applies. -/
def linearizedLoad (F : ConjugateLoad V) : V →L[ℂ] ℂ :=
  ({ toFun := fun w => star (F w)
     map_add' := by intros; simp
     map_smul' := by intros; simp } : V →ₗ[ℂ] ℂ).mkContinuous ‖F‖
    (fun w => by simpa using F.le_opNorm w)

@[simp] theorem linearizedLoad_apply (F : ConjugateLoad V) (w : V) :
    linearizedLoad F w = star (F w) := rfl

def loadRiesz (F : ConjugateLoad V) : V :=
  (InnerProductSpace.toDual ℂ V).symm (linearizedLoad F)

theorem loadRiesz_spec (F : ConjugateLoad V) (w : V) :
    F w = ⟪w, loadRiesz F⟫_ℂ := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)
    (x := w) (y := linearizedLoad F)
  calc
    F w = star (linearizedLoad F w) := by simp only [linearizedLoad_apply, star_star]
    _ = star ⟪loadRiesz F, w⟫_ℂ := congrArg star h.symm
    _ = ⟪w, loadRiesz F⟫_ℂ := by rw [Complex.star_def, inner_conj_symm]

theorem loadRiesz_unique (F : ConjugateLoad V) (z : V)
    (hz : ∀ w, F w = ⟪w, z⟫_ℂ) : z = loadRiesz F :=
  ext_inner_left ℂ (fun w => (hz w).symm.trans (loadRiesz_spec F w))

theorem loadRiesz_norm (F : ConjugateLoad V) : ‖loadRiesz F‖ = ‖F‖ := by
  have hn : ‖linearizedLoad F‖ = ‖F‖ := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro w
      simpa using F.le_opNorm w
    · apply F.opNorm_le_bound (norm_nonneg _)
      intro w
      simpa using (linearizedLoad F).le_opNorm w
  simpa [loadRiesz] using ((InnerProductSpace.toDual ℂ V).symm.norm_map
    (linearizedLoad F)).trans hn

@[simp] theorem loadRiesz_add (F G : ConjugateLoad V) :
    loadRiesz (F + G) = loadRiesz F + loadRiesz G := by
  apply Eq.symm
  apply loadRiesz_unique
  intro w
  simp [loadRiesz_spec, inner_add_right]

@[simp] theorem loadRiesz_smul (c : ℂ) (F : ConjugateLoad V) :
    loadRiesz (c • F) = c • loadRiesz F := by
  apply Eq.symm
  apply loadRiesz_unique
  intro w
  simp [loadRiesz_spec, inner_smul_right]

/-- The complex-linear isometric Riesz map for conjugate-dual loads. -/
def loadRieszLinearIsometry : ConjugateLoad V →ₗᵢ[ℂ] V where
  toFun := loadRiesz
  map_add' := loadRiesz_add
  map_smul' := loadRiesz_smul
  norm_map' := loadRiesz_norm

/-- Riesz representative in the second slot; the existing mathlib map
represents the form in the first slot, so its adjoint is required. -/
def formRepresentative (a : Spatial.Analysis.BoundedForm V) : V →L[ℂ] V :=
  (InnerProductSpace.continuousLinearMapOfBilin a).adjoint

theorem formRepresentative_spec (a : Spatial.Analysis.BoundedForm V) (w u : V) :
    a w u = ⟪w, formRepresentative a u⟫_ℂ := by
  rw [formRepresentative, ContinuousLinearMap.adjoint_inner_right]
  exact (InnerProductSpace.continuousLinearMapOfBilin_apply a w u).symm

theorem formRepresentative_unique (a : Spatial.Analysis.BoundedForm V) (T : V →L[ℂ] V)
    (hT : ∀ w u, a w u = ⟪w, T u⟫_ℂ) : T = formRepresentative a := by
  ext u
  exact ext_inner_left ℂ (fun w => (hT w u).symm.trans (formRepresentative_spec a w u))

theorem formRepresentative_norm_le (a : Spatial.Analysis.BoundedForm V) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ w u, ‖a w u‖ ≤ C * ‖w‖ * ‖u‖) :
    ‖formRepresentative a‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  have hp := ha (formRepresentative a u) u
  rw [formRepresentative_spec, inner_self_eq_norm_sq_to_K] at hp
  change ‖((‖formRepresentative a u‖ : ℂ) ^ 2)‖ ≤
    C * ‖formRepresentative a u‖ * ‖u‖ at hp
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm] at hp
  by_cases hz : formRepresentative a u = 0
  · simp only [hz, norm_zero]
    exact mul_nonneg hC (norm_nonneg u)
  · have hn := norm_pos_iff.mpr hz
    nlinarith

theorem formRepresentative_selfadjoint (a : Spatial.Analysis.BoundedForm V)
    (ha : ∀ w u, a w u = star (a u w)) :
    (formRepresentative a).adjoint = formRepresentative a := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro w u
  rw [← inner_conj_symm, ← formRepresentative_spec, ha u w]
  simpa [Complex.star_def] using formRepresentative_spec a w u

/-- ElectronPhononSpace sources are represented by the actual adjoint of the embedding. -/
theorem physicalLoad_spec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (j : V →L[ℂ] H) (f : H) (w : V) :
    ⟪j w, f⟫_ℂ = ⟪w, j.adjoint f⟫_ℂ :=
  (j.adjoint_inner_right w f).symm

/-- A concrete complex-valued orientation test, including multiplication by `I`. -/
example (z w : ℂ) :
    (innerSLFlip ℂ (Complex.I * z)) w = Complex.I * (innerSLFlip ℂ z) w := by
  simp [innerSLFlip_apply_apply, ← smul_eq_mul]

end Spatial.Forms

end
end

section

/-! MomentumChange: canonical momentum-change bounds and isolated one-particle coordinates.
The bounded coordinate-change construction and number-form comparison are still
being integrated; no pending proposition is installed as a hypothesis. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Forms

def momentumChangeConstant (P Q : Spatial.EuclideanSpace3) : ℝ := Real.sqrt (2 * (1 + ‖P - Q‖ ^ 2))

theorem energyWeight_change_sq (P Q : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    energyWeight P n k ^ 2 ≤ 2 * (1 + ‖P - Q‖ ^ 2) * energyWeight Q n k ^ 2 := by
  have ht : ‖totalMomentum n k - P‖ ≤ ‖totalMomentum n k - Q‖ + ‖P - Q‖ := by
    have h := norm_sub_le (totalMomentum n k - Q) (P - Q)
    have he : totalMomentum n k - Q - (P - Q) = totalMomentum n k - P := by module
    rwa [he] at h
  have hs : ‖totalMomentum n k - P‖ ^ 2 ≤
      2 * ‖totalMomentum n k - Q‖ ^ 2 + 2 * ‖P - Q‖ ^ 2 := by
    nlinarith [norm_nonneg (totalMomentum n k - P), norm_nonneg (totalMomentum n k - Q),
      norm_nonneg (P - Q), sq_nonneg (‖totalMomentum n k - Q‖ - ‖P - Q‖)]
  rw [energyWeight_sq, energyWeight_sq]
  unfold freeSymbol
  nlinarith [Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (sq_nonneg ‖P - Q‖) (freeSymbol_nonneg Q n k)]

def energyWeightRatio (P Q : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) : ℝ :=
  energyWeight P n k / energyWeight Q n k

theorem energyWeightRatio_measurable (P Q : Spatial.EuclideanSpace3) (n : ℕ) :
    Measurable (energyWeightRatio P Q n) :=
  (energyWeight_measurable P n).div (energyWeight_measurable Q n)

theorem energyWeightRatio_nonneg (P Q : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    0 ≤ energyWeightRatio P Q n k :=
  div_nonneg (zero_le_one.trans (energyWeight_ge_one P n k))
    (zero_le_one.trans (energyWeight_ge_one Q n k))

theorem energyWeightRatio_bound (P Q : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    energyWeightRatio P Q n k ≤ momentumChangeConstant P Q := by
  have hw : 0 < energyWeight Q n k := zero_lt_one.trans_le (energyWeight_ge_one Q n k)
  have hc : 0 ≤ momentumChangeConstant P Q := Real.sqrt_nonneg _
  have hcs : momentumChangeConstant P Q ^ 2 = 2 * (1 + ‖P - Q‖ ^ 2) :=
    Real.sq_sqrt (by positivity)
  unfold energyWeightRatio
  apply (div_le_iff₀ hw).mpr
  apply (sq_le_sq₀ (zero_le_one.trans (energyWeight_ge_one P n k)) (mul_nonneg hc hw.le)).mp
  rw [mul_pow, hcs]
  exact energyWeight_change_sq P Q n k

theorem energyWeightRatio_permutation (P Q : Spatial.EuclideanSpace3) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (k : Spatial.Bosons.Coordinates n) :
    energyWeightRatio P Q n (fun i => k (τ i)) = energyWeightRatio P Q n k := by
  simp only [energyWeightRatio, energyWeight_permutation]

/-- Isolated one-particle graph weight; the inherited full Fock weight has an
additional one. These spaces must not share Riesz representatives by fiat. -/
def oneParticleEnergyWeight (P k : Spatial.EuclideanSpace3) : ℝ := Real.sqrt (1 + ‖k - P‖ ^ 2)

theorem oneParticleEnergyWeight_measurable (P : Spatial.EuclideanSpace3) :
    Measurable (oneParticleEnergyWeight P) := by unfold oneParticleEnergyWeight; fun_prop

theorem oneParticleEnergyWeight_ge_one (P k : Spatial.EuclideanSpace3) : 1 ≤ oneParticleEnergyWeight P k := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg ‖k - P‖]

abbrev OneParticleEnergySpace (P : Spatial.EuclideanSpace3) :=
  Spatial.HilbertSpace.WeightedL2 ℂ (oneParticleEnergyWeight P) (volume : Measure Spatial.EuclideanSpace3)

def oneParticleEnergyEmbedding (P : Spatial.EuclideanSpace3) : OneParticleEnergySpace P →L[ℂ] Spatial.OnePhonon :=
  Spatial.HilbertSpace.WeightedL2.embed (oneParticleEnergyWeight_measurable P) (oneParticleEnergyWeight_ge_one P)

theorem oneParticleEnergyEmbedding_injective (P : Spatial.EuclideanSpace3) :
    Function.Injective (oneParticleEnergyEmbedding P) :=
  Spatial.HilbertSpace.WeightedL2.embed_injective (oneParticleEnergyWeight_measurable P) (oneParticleEnergyWeight_ge_one P)

theorem oneParticleEnergyEmbedding_norm_le (P : Spatial.EuclideanSpace3) (f : OneParticleEnergySpace P) :
    ‖oneParticleEnergyEmbedding P f‖ ≤ ‖f‖ :=
  Spatial.HilbertSpace.WeightedL2.embed_norm_le (oneParticleEnergyWeight_measurable P) (oneParticleEnergyWeight_ge_one P) f
/-- Restrict the retained bounded multiplier to the actual symmetric sector. -/
def boundedSymmetricMultiplier (n : ℕ) (m : Spatial.Bosons.Coordinates n → ℂ)
    (hm : Measurable m) {C : ℝ} (hb : ∀ k, ‖m k‖ ≤ C)
    (hp : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k) :
    Spatial.Bosons.symmetricSector n →L[ℂ] Spatial.Bosons.symmetricSector n := by
  let L := (Spatial.Analysis.boundedMultiplier m hm (Eventually.of_forall hb)).comp
    (Spatial.Bosons.symmetricInclusion n).toContinuousLinearMap
  apply L.codRestrict (Spatial.Bosons.symmetricSector n).toSubmodule
  intro u
  apply (Spatial.Bosons.symmetricSector_mem_iff n _).mpr
  intro τ
  have hs := (Spatial.Bosons.symmetricSector_mem_iff n _).mp u.property τ
  have he := Spatial.Analysis.boundedMultiplier_ae m hm (Eventually.of_forall hb)
    ((Spatial.Bosons.symmetricInclusion n) u)
  filter_upwards [he, (Spatial.Bosons.coordinatePermutation_preserving n τ).quasiMeasurePreserving.ae he, hs]
    with k hout hin hs
  simp only [Spatial.Bosons.coordinatePermutation_eq] at hin
  change L u (fun i => k (τ i)) = L u k
  simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [← hin, ← hout, hp τ k]
  change (m k) • (u : Spatial.Bosons.AmbientSector n) (fun i => k (τ i)) =
    (m k) • (u : Spatial.Bosons.AmbientSector n) k
  rw [hs]

theorem boundedSymmetricMultiplier_norm (n : ℕ) (m : Spatial.Bosons.Coordinates n → ℂ)
    (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k, ‖m k‖ ≤ C)
    (hp : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k) :
    ‖boundedSymmetricMultiplier n m hm hb hp‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  change ‖Spatial.Analysis.boundedMultiplier m hm (Eventually.of_forall hb)
    ((Spatial.Bosons.symmetricInclusion n) u)‖ ≤ C * ‖u‖
  have h := (Spatial.Analysis.boundedMultiplier m hm (Eventually.of_forall hb)).le_opNorm
    ((Spatial.Bosons.symmetricInclusion n) u)
  exact h.trans (by
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right
      (Spatial.Analysis.boundedMultiplier_opNorm_le m hm hC (Eventually.of_forall hb)) (norm_nonneg _))

theorem energyWeightRatio_complex_bound (P Q : Spatial.EuclideanSpace3) (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    ‖(energyWeightRatio P Q n k : ℂ)‖ ≤ momentumChangeConstant P Q := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energyWeightRatio_nonneg P Q n k)]
  exact energyWeightRatio_bound P Q n k

def sectorEnergyChange (P Q : Spatial.EuclideanSpace3) : ∀ n, Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n
  | 0 => (energyWeightRatio P Q 0 0 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | n+1 => boundedSymmetricMultiplier (n+1) (fun k => (energyWeightRatio P Q (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (energyWeightRatio_measurable P Q (n+1)))
      (energyWeightRatio_complex_bound P Q (n+1))
      (fun τ k => congrArg Complex.ofReal (energyWeightRatio_permutation P Q (n+1) τ k))

theorem sectorEnergyChange_norm (P Q : Spatial.EuclideanSpace3) (n : ℕ) :
    ‖sectorEnergyChange P Q n‖ ≤ momentumChangeConstant P Q := by
  cases n with
  | zero =>
    change ‖(energyWeightRatio P Q 0 0 : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ _
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact energyWeightRatio_complex_bound P Q 0 0
  | succ n =>
    exact boundedSymmetricMultiplier_norm (n+1) (fun k => (energyWeightRatio P Q (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (energyWeightRatio_measurable P Q (n+1)))
      (Real.sqrt_nonneg _) (energyWeightRatio_complex_bound P Q (n+1))
      (fun τ k => congrArg Complex.ofReal (energyWeightRatio_permutation P Q (n+1) τ k))

/-- Coordinates preserving the physical vector: target momentum P, source Q. -/
def energyCoordinateChange (P Q : Spatial.EuclideanSpace3) : EnergySpace Q →L[ℂ] EnergySpace P :=
  (energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Spatial.HilbertSpace.diagonalMap (sectorEnergyChange P Q) (Real.sqrt_nonneg _) (sectorEnergyChange_norm P Q)).comp
      (energyCoordinates Q).toLinearIsometry.toContinuousLinearMap)

theorem energyCoordinateChange_norm_le (P Q : Spatial.EuclideanSpace3) :
    ‖energyCoordinateChange P Q‖ ≤ momentumChangeConstant P Q := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖(energyCoordinates P).symm (Spatial.HilbertSpace.diagonalMap (sectorEnergyChange P Q)
    (Real.sqrt_nonneg _) (sectorEnergyChange_norm P Q) (energyCoordinates Q x))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  change ‖Spatial.HilbertSpace.diagonalLinear (sectorEnergyChange P Q)
    (sectorEnergyChange_norm P Q) (energyCoordinates Q x)‖ ≤ _
  have h := Spatial.HilbertSpace.diagonal_norm_bound (sectorEnergyChange P Q) (Real.sqrt_nonneg _)
    (sectorEnergyChange_norm P Q) (energyCoordinates Q x)
  rw [(energyCoordinates Q).norm_map x] at h
  exact h

theorem boundedSymmetricMultiplier_ae (n : ℕ) (m : Spatial.Bosons.Coordinates n → ℂ)
    (hm : Measurable m) {C : ℝ} (hb : ∀ k, ‖m k‖ ≤ C)
    (hp : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    (u : Spatial.Bosons.symmetricSector n) :
    (fun k => m k • (u : Spatial.Bosons.AmbientSector n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
      (boundedSymmetricMultiplier n m hm hb hp u : Spatial.Bosons.AmbientSector n) := by
  have h := Spatial.Analysis.boundedMultiplier_ae m hm (Eventually.of_forall hb)
    ((Spatial.Bosons.symmetricInclusion n) u)
  change (fun k => m k • ((Spatial.Bosons.symmetricInclusion n) u) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
    Spatial.Analysis.boundedMultiplier m hm (Eventually.of_forall hb) ((Spatial.Bosons.symmetricInclusion n) u)
  exact h

theorem sectorEnergyChange_ae (P Q : Spatial.EuclideanSpace3) (n : ℕ) (u : Spatial.Bosons.Sector n) :
    (fun k => (energyWeightRatio P Q n k : ℂ) • physicalSector n u k) =ᵐ[Spatial.Bosons.sectorMeasure n]
      physicalSector n (sectorEnergyChange P Q n u) := by
  cases n with
  | zero =>
    filter_upwards [Spatial.Bosons.vacuumAdapter_ae u,
      Spatial.Bosons.vacuumAdapter_ae (sectorEnergyChange P Q 0 u)] with k hu hv
    change (energyWeightRatio P Q 0 k : ℂ) * Spatial.Bosons.vacuumAdapterIsometry u k =
      Spatial.Bosons.vacuumAdapterIsometry (sectorEnergyChange P Q 0 u) k
    rw [hu, hv, show k = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact boundedSymmetricMultiplier_ae (n+1) (fun k => (energyWeightRatio P Q (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (energyWeightRatio_measurable P Q (n+1)))
      (energyWeightRatio_complex_bound P Q (n+1))
      (fun τ k => congrArg Complex.ofReal (energyWeightRatio_permutation P Q (n+1) τ k)) u

theorem energyCoordinateChange_apply (P Q : Spatial.EuclideanSpace3) (x : EnergySpace Q) (n : ℕ) :
    energyCoordinates P (energyCoordinateChange P Q x) n =
      sectorEnergyChange P Q n (energyCoordinates Q x n) := by
  change energyCoordinates P ((energyCoordinates P).symm
    (Spatial.HilbertSpace.diagonalMap (sectorEnergyChange P Q) (Real.sqrt_nonneg _)
      (sectorEnergyChange_norm P Q) (energyCoordinates Q x))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem energyCoordinateChange_intertwines (P Q : Spatial.EuclideanSpace3) (x : EnergySpace Q) :
    energyEmbedding P (energyCoordinateChange P Q x) = energyEmbedding Q x := by
  apply lp.ext
  funext n
  apply (physicalSector n).injective
  apply Lp.ext
  have hp := energyEmbedding_weighted_ae P (energyCoordinateChange P Q x) n
  rw [energyCoordinateChange_apply] at hp
  filter_upwards [hp, energyEmbedding_weighted_ae Q x n,
    sectorEnergyChange_ae P Q n (energyCoordinates Q x n)] with k hp hq hi
  simp only [smul_eq_mul] at hp hq hi
  have hn : energyWeight Q n k ≠ 0 := ne_of_gt (zero_lt_one.trans_le (energyWeight_ge_one Q n k))
  have hr : energyWeightRatio P Q n k * energyWeight Q n k = energyWeight P n k := by
    unfold energyWeightRatio
    exact div_mul_cancel₀ _ hn
  have hw : (energyWeight P n k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (energyWeight_ge_one P n k)))
  apply mul_left_cancel₀ hw
  calc
    (energyWeight P n k : ℂ) * physicalSector n (energyEmbedding P (energyCoordinateChange P Q x) n) k =
        physicalSector n (sectorEnergyChange P Q n (energyCoordinates Q x n)) k := hp
    _ = (energyWeightRatio P Q n k : ℂ) * physicalSector n (energyCoordinates Q x n) k := hi.symm
    _ = ((energyWeightRatio P Q n k : ℂ) * (energyWeight Q n k : ℂ)) *
        physicalSector n (energyEmbedding Q x n) k := by rw [← hq, mul_assoc]
    _ = (energyWeight P n k : ℂ) * physicalSector n (energyEmbedding Q x n) k := by
      rw [← Complex.ofReal_mul, hr]

theorem energyCoordinateChange_inverse (P Q : Spatial.EuclideanSpace3) :
    (energyCoordinateChange Q P).comp (energyCoordinateChange P Q) = .id ℂ (EnergySpace Q) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (energyEmbedding_injective Q)
  change energyEmbedding Q (energyCoordinateChange Q P (energyCoordinateChange P Q x)) = energyEmbedding Q x
  rw [energyCoordinateChange_intertwines, energyCoordinateChange_intertwines]

theorem energyEmbedding_ranges_eq (P Q : Spatial.EuclideanSpace3) :
    Set.range (energyEmbedding P) = Set.range (energyEmbedding Q) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨energyCoordinateChange Q P x, energyCoordinateChange_intertwines Q P x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨energyCoordinateChange P Q x, energyCoordinateChange_intertwines P Q x⟩

theorem energyCoordinateChange_norm_sq (P Q : Spatial.EuclideanSpace3) :
    ‖energyCoordinateChange P Q‖ ^ 2 ≤ 2 * (1 + ‖P - Q‖ ^ 2) := by
  have h := (sq_le_sq₀ (norm_nonneg (energyCoordinateChange P Q))
    (Real.sqrt_nonneg (2 * (1 + ‖P - Q‖ ^ 2)))).mpr (energyCoordinateChange_norm_le P Q)
  exact h.trans_eq (Real.sq_sqrt (by positivity))

/-- Particle selection on weighted coordinates, preserving exactly that selection physically. -/
def energySectorProjection (P : Spatial.EuclideanSpace3) (m : ℕ) : EnergySpace P →L[ℂ] EnergySpace P :=
  (energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((sectorProjection m).comp (energyCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem energySectorProjection_apply (P : Spatial.EuclideanSpace3) (m n : ℕ) (x : EnergySpace P) :
    energyCoordinates P (energySectorProjection P m x) n =
      if n = m then energyCoordinates P x n else 0 := by
  change (lp.single 2 m (energyCoordinates P x m)) n = _
  by_cases h : n = m
  · subst n
    simp
  · simp [lp.single_apply, h]

theorem energySectorProjection_norm_le (P : Spatial.EuclideanSpace3) (m : ℕ) (x : EnergySpace P) :
    ‖energySectorProjection P m x‖ ≤ ‖x‖ := by
  change ‖sectorProjection m (energyCoordinates P x)‖ ≤ ‖x‖
  exact (sectorProjection_norm_le m _).trans_eq ((energyCoordinates P).norm_map x)

theorem energySectorProjection_intertwines (P : Spatial.EuclideanSpace3) (m : ℕ) (x : EnergySpace P) :
    energyEmbedding P (energySectorProjection P m x) = sectorProjection m (energyEmbedding P x) := by
  apply lp.ext
  funext n
  rw [energyEmbedding_apply, energySectorProjection_apply]
  change sectorEnergyEmbedding P n (if n = m then energyCoordinates P x n else 0) =
    (lp.single 2 m (energyEmbedding P x m)) n
  by_cases h : n = m
  · subst n
    simp only [ite_true, lp.single_apply, Pi.single_eq_same, energyEmbedding_apply]
  · simp [h, lp.single_apply]

def energyLowProjection (P : Spatial.EuclideanSpace3) (m : ℕ) : EnergySpace P →L[ℂ] EnergySpace P :=
  (energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lowSectorProjection m).comp (energyCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem energyLowProjection_apply (P : Spatial.EuclideanSpace3) (m n : ℕ) (x : EnergySpace P) :
    energyCoordinates P (energyLowProjection P m x) n =
      if n ≤ m then energyCoordinates P x n else 0 :=
  Spatial.Bosons.cutoff_apply Spatial.Bosons.Sector m (energyCoordinates P x) n

theorem energyLowProjection_norm_le (P : Spatial.EuclideanSpace3) (m : ℕ) (x : EnergySpace P) :
    ‖energyLowProjection P m x‖ ≤ ‖x‖ := by
  change ‖lowSectorProjection m (energyCoordinates P x)‖ ≤ ‖x‖
  exact (lowSectorProjection_norm_le m _).trans_eq ((energyCoordinates P).norm_map x)

theorem energyLowProjection_intertwines (P : Spatial.EuclideanSpace3) (m : ℕ) (x : EnergySpace P) :
    energyEmbedding P (energyLowProjection P m x) = lowSectorProjection m (energyEmbedding P x) := by
  apply lp.ext
  funext n
  rw [energyEmbedding_apply, energyLowProjection_apply]
  change sectorEnergyEmbedding P n (if n ≤ m then energyCoordinates P x n else 0) =
    Spatial.Bosons.cutoff Spatial.Bosons.Sector m (energyEmbedding P x) n
  rw [Spatial.Bosons.cutoff_apply]
  split_ifs <;> simp only [map_zero, energyEmbedding_apply]

def energyHighProjection (P : Spatial.EuclideanSpace3) (m : ℕ) : EnergySpace P →L[ℂ] EnergySpace P :=
  (energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((highSectorProjection m).comp (energyCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem energyHighProjection_apply (P : Spatial.EuclideanSpace3) (m n : ℕ) (x : EnergySpace P) :
    energyCoordinates P (energyHighProjection P m x) n =
      if m ≤ n then energyCoordinates P x n else 0 :=
  highSectorProjection_apply m (energyCoordinates P x) n

theorem energyHighProjection_norm_le (P : Spatial.EuclideanSpace3) (m : ℕ) (x : EnergySpace P) :
    ‖energyHighProjection P m x‖ ≤ ‖x‖ := by
  change ‖highSectorProjection m (energyCoordinates P x)‖ ≤ ‖x‖
  exact (highSectorProjection_norm_le m _).trans_eq ((energyCoordinates P).norm_map x)

theorem energyHighProjection_intertwines (P : Spatial.EuclideanSpace3) (m : ℕ) (x : EnergySpace P) :
    energyEmbedding P (energyHighProjection P m x) = highSectorProjection m (energyEmbedding P x) := by
  apply lp.ext
  funext n
  rw [energyEmbedding_apply, energyHighProjection_apply, highSectorProjection_apply]
  split_ifs <;> simp only [map_zero, energyEmbedding_apply]

theorem sectorEnergyEmbedding_weighted_ae (P : Spatial.EuclideanSpace3) (n : ℕ) (u : Spatial.Bosons.Sector n) :
    (fun k => (energyWeight P n k : ℂ) • physicalSector n (sectorEnergyEmbedding P n u) k)
      =ᵐ[Spatial.Bosons.sectorMeasure n] physicalSector n u := by
  have h := energyEmbedding_weighted_ae P
    ((energyCoordinates P).symm (lp.single 2 n u)) n
  simpa only [energyEmbedding_apply, LinearIsometryEquiv.apply_symm_apply, lp.single_apply,
    Pi.single_eq_same] using h

theorem energySectorProjection_pairing (P : Spatial.EuclideanSpace3) (m : ℕ) (x y : EnergySpace P) :
    ⟪energySectorProjection P m x, y⟫_ℂ = ⟪x, energySectorProjection P m y⟫_ℂ :=
  sectorProjection_pairing m (energyCoordinates P x) (energyCoordinates P y)

theorem energyLowProjection_pairing (P : Spatial.EuclideanSpace3) (m : ℕ) (x y : EnergySpace P) :
    ⟪energyLowProjection P m x, y⟫_ℂ = ⟪x, energyLowProjection P m y⟫_ℂ :=
  lowSectorProjection_pairing m (energyCoordinates P x) (energyCoordinates P y)

theorem energyHighProjection_pairing (P : Spatial.EuclideanSpace3) (m : ℕ) (x y : EnergySpace P) :
    ⟪energyHighProjection P m x, y⟫_ℂ = ⟪x, energyHighProjection P m y⟫_ℂ :=
  highSectorProjection_pairing m (energyCoordinates P x) (energyCoordinates P y)

theorem energySectorProjection_adjoint (P : Spatial.EuclideanSpace3) (m : ℕ) :
    (energySectorProjection P m).adjoint = energySectorProjection P m := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (energySectorProjection_pairing P m)

theorem energyLowProjection_adjoint (P : Spatial.EuclideanSpace3) (m : ℕ) :
    (energyLowProjection P m).adjoint = energyLowProjection P m := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (energyLowProjection_pairing P m)

theorem energyHighProjection_adjoint (P : Spatial.EuclideanSpace3) (m : ℕ) :
    (energyHighProjection P m).adjoint = energyHighProjection P m := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (energyHighProjection_pairing P m)

end SpatialInteraction

end
end
