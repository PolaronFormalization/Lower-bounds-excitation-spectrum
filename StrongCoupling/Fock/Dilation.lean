module

public import MathPhys.QFT.Fock.Coordinates
public import MathPhys.QFT.Fock.NumberPower
public import MathPhys.QFT.Fock.Vacuum
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Ring

/-!
# Unitary dilation of boson momenta

A positive dilation factor `a` acts on a one-particle wave function by
`f(k) ↦ a^(3/2) f(a k)`. On an `n`-particle sector the Jacobian is
`a^(3n)`. We use the library's realization of every sector inside
product L², including its scalar vacuum.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

/-- The square root of the Jacobian for simultaneous dilation of all momenta. -/
def dilationWeight (a : ℝ) (n : ℕ) : ℝ := (a * Real.sqrt a) ^ n

theorem dilationWeight_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    dilationWeight a n ^ 2 = a ^ Module.finrank ℝ (Configuration n) := by
  have hd : Module.finrank ℝ (Configuration n) = 3 * n := by
    simp [Configuration, Momentum, Module.finrank_pi_fintype, mul_comm]
  rw [hd, pow_mul, dilationWeight, ← pow_mul, Nat.mul_comm n 2, pow_mul,
    mul_pow, Real.sq_sqrt ha.le, ← pow_succ]

theorem dilationWeight_mul_inv {a : ℝ} (ha : 0 < a) (n : ℕ) :
    dilationWeight a n * dilationWeight a⁻¹ n = 1 := by
  rw [dilationWeight, dilationWeight, Real.sqrt_inv, ← mul_inv, ← mul_pow,
    mul_inv_cancel₀ (mul_pos ha (Real.sqrt_pos.mpr ha)).ne', one_pow]

local instance (n : ℕ) : (sectorMeasure n).IsAddHaarMeasure := by
  unfold sectorMeasure
  infer_instance

theorem dilation_quasiMeasurePreserving {a : ℝ} (ha : 0 < a) (n : ℕ) :
    QuasiMeasurePreserving (fun k : Configuration n => a • k)
      (sectorMeasure n) (sectorMeasure n) :=
  Measure.quasiMeasurePreserving_smul _ ha.ne'

def ambientDilationRep (a : ℝ) (n : ℕ) (u : AmbientSector n) (k : Configuration n) : ℂ :=
  (dilationWeight a n : ℂ) * u (a • k)

theorem ambientDilationRep_memLp (a : ℝ) (ha : 0 < a) (n : ℕ) (u : AmbientSector n) :
    MemLp (ambientDilationRep a n u) 2 (sectorMeasure n) := by
  have hu := (Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)
  have hm : Integrable (fun k : Configuration n => ‖u k‖ ^ 2)
      (Measure.map (fun k : Configuration n => a • k) (sectorMeasure n)) := by
    rw [Measure.map_addHaar_smul _ ha.ne']
    exact hu.smul_measure ENNReal.ofReal_ne_top
  have hmeas : StronglyMeasurable (ambientDilationRep a n u) :=
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_const_smul a)).const_mul _
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  simpa only [ambientDilationRep, norm_mul, mul_pow, Function.comp_def] using
    (hm.comp_aemeasurable (measurable_const_smul a).aemeasurable).const_mul
      (‖(dilationWeight a n : ℂ)‖ ^ 2)

private theorem ambientDilationRep_integral (a : ℝ) (ha : 0 < a) (n : ℕ) (u : AmbientSector n) :
    (∫ k, ‖ambientDilationRep a n u k‖ ^ 2 ∂sectorMeasure n) = ∫ k, ‖u k‖ ^ 2 ∂sectorMeasure n := by
  have hj := (integral_map (μ := sectorMeasure n) (measurable_const_smul a).aemeasurable
    ((Lp.stronglyMeasurable u).norm.pow 2).aestronglyMeasurable)
  rw [Measure.map_addHaar_smul _ ha.ne', integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    abs_of_pos (inv_pos.mpr (pow_pos ha _))] at hj
  simp only [ambientDilationRep, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Pi.pow_apply] at hj
  rw [integral_const_mul, ← hj, dilationWeight_sq ha, ← mul_assoc,
    mul_inv_cancel₀ (pow_pos ha _).ne', one_mul]

def ambientDilationMap (a : ℝ) (ha : 0 < a) (n : ℕ) (u : AmbientSector n) : AmbientSector n :=
  (ambientDilationRep_memLp a ha n u).toLp _

private theorem ambientDilationMap_ae (a : ℝ) (ha : 0 < a) (n : ℕ) (u : AmbientSector n) :
    ambientDilationMap a ha n u =ᵐ[sectorMeasure n] ambientDilationRep a n u :=
  (ambientDilationRep_memLp a ha n u).coeFn_toLp

/-- Pullback with its Jacobian normalization, before restriction to symmetric states. -/
def ambientDilation (a : ℝ) (ha : 0 < a) (n : ℕ) : AmbientSector n →ₗᵢ[ℂ] AmbientSector n where
  toFun := ambientDilationMap a ha n
  map_add' u v := by
    apply Lp.ext
    filter_upwards [ambientDilationMap_ae a ha n (u + v), ambientDilationMap_ae a ha n u, ambientDilationMap_ae a ha n v,
      Lp.coeFn_add (ambientDilationMap a ha n u) (ambientDilationMap a ha n v),
      (dilation_quasiMeasurePreserving ha n).ae (Lp.coeFn_add u v)] with k h huv hv hs hsum
    rw [hs, Pi.add_apply, h, huv, hv]
    simp only [ambientDilationRep, hsum, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [ambientDilationMap_ae a ha n (c • u), ambientDilationMap_ae a ha n u,
      Lp.coeFn_smul c (ambientDilationMap a ha n u),
      (dilation_quasiMeasurePreserving ha n).ae (Lp.coeFn_smul c u)] with k h hu hs hmul
    rw [RingHom.id_apply, hs, Pi.smul_apply, h, hu]
    simp only [ambientDilationRep, hmul, Pi.smul_apply, smul_eq_mul]
    ring
  norm_map' u := by
    change ‖ambientDilationMap a ha n u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ), MathPhys.L2.norm_sq (𝕜 := ℂ)]
    exact (integral_congr_ae ((ambientDilationMap_ae a ha n u).mono
      (fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx))).trans (ambientDilationRep_integral a ha n u)

theorem ambientDilation_ae (a : ℝ) (ha : 0 < a) (n : ℕ) (u : AmbientSector n) :
    ambientDilation a ha n u =ᵐ[sectorMeasure n]
      fun k => (dilationWeight a n : ℂ) * u (a • k) :=
  ambientDilationMap_ae a ha n u

theorem ambientDilation_inverse (a : ℝ) (ha : 0 < a) (n : ℕ) (u : AmbientSector n) :
    ambientDilation a ha n (ambientDilation a⁻¹ (inv_pos.mpr ha) n u) = u := by
  apply Lp.ext
  filter_upwards [ambientDilation_ae a ha n (ambientDilation a⁻¹ (inv_pos.mpr ha) n u),
    (dilation_quasiMeasurePreserving ha n).ae (ambientDilation_ae a⁻¹ (inv_pos.mpr ha) n u)]
    with k ht hs
  rw [ht, hs, ← mul_assoc, ← Complex.ofReal_mul, dilationWeight_mul_inv ha,
    Complex.ofReal_one, one_mul, inv_smul_smul₀ ha.ne']

theorem ambientDilation_mem (a : ℝ) (ha : 0 < a) (n : ℕ) (u : AmbientSector n)
    (hu : u ∈ symmetricSector n) : ambientDilation a ha n u ∈ symmetricSector n := by
  apply (symmetricSector_mem_iff n _).mpr
  intro τ
  have hs := (dilation_quasiMeasurePreserving ha n).ae ((symmetricSector_mem_iff n u).mp hu τ)
  have hd := ambientDilation_ae a ha n u
  filter_upwards [hd, (permute_preserving n τ).quasiMeasurePreserving.ae hd, hs] with k hk ht hp
  simp only [permute_eq] at ht
  rw [ht, hk]
  exact congrArg (fun z : ℂ => (dilationWeight a n : ℂ) * z) hp

/-- The vacuum is fixed and each positive sector remains symmetric. -/
def sectorDilationMap (a : ℝ) (ha : 0 < a) : (n : ℕ) → Sector n →ₗᵢ[ℂ] Sector n
  | 0 => LinearIsometry.id
  | n + 1 =>
    { toLinearMap := ((ambientDilation a ha (n + 1)).toLinearMap.comp
        (sectorEmbedding (n + 1)).toLinearMap).codRestrict
        (symmetricSector (n + 1)).toSubmodule
        (fun u => ambientDilation_mem a ha _ _ (sectorEmbedding_mem _ u))
      norm_map' := fun u => (ambientDilation a ha (n + 1)).norm_map (sectorEmbedding (n + 1) u) }

theorem sectorDilationMap_embedding (a : ℝ) (ha : 0 < a) (n : ℕ) (u : Sector n) :
    sectorEmbedding n (sectorDilationMap a ha n u) = ambientDilation a ha n (sectorEmbedding n u) := by
  cases n with
  | succ n => rfl
  | zero =>
    change ℂ at u
    change vacuumEmbedding u = ambientDilation a ha 0 (vacuumEmbedding u)
    apply Lp.ext
    filter_upwards [ambientDilation_ae a ha 0 (vacuumEmbedding u), vacuumEmbedding_ae u,
      (dilation_quasiMeasurePreserving ha 0).ae (vacuumEmbedding_ae u)] with k hd hu hs
    rw [hd, hu, hs]
    simp [dilationWeight]

theorem sectorDilationMap_inverse (a : ℝ) (ha : 0 < a) (n : ℕ) (u : Sector n) :
    sectorDilationMap a ha n (sectorDilationMap a⁻¹ (inv_pos.mpr ha) n u) = u := by
  apply (sectorEmbedding n).injective
  rw [sectorDilationMap_embedding, sectorDilationMap_embedding, ambientDilation_inverse]

/-- Simultaneous scaling in a fixed symmetric sector. -/
def sectorDilation (a : ℝ) (ha : 0 < a) (n : ℕ) : Sector n ≃ₗᵢ[ℂ] Sector n :=
  LinearIsometryEquiv.ofSurjective (sectorDilationMap a ha n)
    (fun u => ⟨_, sectorDilationMap_inverse a ha n u⟩)

theorem sectorDilation_embedding (a : ℝ) (ha : 0 < a) (n : ℕ) (u : Sector n) :
    sectorEmbedding n (sectorDilation a ha n u) = ambientDilation a ha n (sectorEmbedding n u) :=
  sectorDilationMap_embedding a ha n u

theorem sectorDilation_ae (a : ℝ) (ha : 0 < a) (n : ℕ) (u : Sector n) :
    sectorEmbedding n (sectorDilation a ha n u) =ᵐ[sectorMeasure n]
      fun k => (dilationWeight a n : ℂ) * sectorEmbedding n u (a • k) := by
  rw [sectorDilation_embedding]
  exact ambientDilation_ae a ha n _

def dilationMap (a : ℝ) (ha : 0 < a) : Space →ₗᵢ[ℂ] Space where
  toFun u := ⟨fun n => sectorDilation a ha n (u n),
    (lp.memℓp u).mono' (fun n => ((sectorDilation a ha n).norm_map (u n)).le)⟩
  map_add' u v := by
    apply lp.ext
    funext n
    exact map_add (sectorDilation a ha n) _ _
  map_smul' c u := by
    apply lp.ext
    funext n
    exact map_smul (sectorDilation a ha n) c (u n)
  norm_map' u := by
    apply le_antisymm <;> apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    · intro n
      exact ((sectorDilation a ha n).norm_map (u n)).le
    · intro n
      exact ((sectorDilation a ha n).norm_map (u n)).ge

theorem dilationMap_inverse (a : ℝ) (ha : 0 < a) (u : Space) :
    dilationMap a ha (dilationMap a⁻¹ (inv_pos.mpr ha) u) = u := by
  apply lp.ext
  funext n
  exact sectorDilationMap_inverse a ha n (u n)

/-- The unitary on the entire bosonic Fock space induced by momentum dilation. -/
def dilation (a : ℝ) (ha : 0 < a) : Space ≃ₗᵢ[ℂ] Space :=
  LinearIsometryEquiv.ofSurjective (dilationMap a ha) (fun u => ⟨_, dilationMap_inverse a ha u⟩)

@[simp] theorem dilation_apply (a : ℝ) (ha : 0 < a) (u : Space) (n : ℕ) :
    dilation a ha u n = sectorDilation a ha n (u n) := rfl

theorem dilation_symm (a : ℝ) (ha : 0 < a) :
    (dilation a ha).symm = dilation a⁻¹ (inv_pos.mpr ha) := by
  apply LinearIsometryEquiv.ext
  intro u
  exact (dilation a ha).symm_apply_eq.mpr (dilationMap_inverse a ha u).symm

@[simp] theorem dilation_vacuum (a : ℝ) (ha : 0 < a) : dilation a ha vacuum = vacuum := by
  apply lp.ext
  funext n
  cases n with
  | zero => rfl
  | succ n => simp

/-- Exact invariance of every maximal number-power domain, in particular the form domain. -/
theorem dilation_mem_numberPower_iff (a : ℝ) (ha : 0 < a) (s : ℝ) (u : Space) :
    dilation a ha u ∈ (numberPower s).domain ↔ u ∈ (numberPower s).domain := by
  simp only [numberPower_domain_iff, dilation_apply, LinearIsometryEquiv.norm_map]

theorem numberPower_dilation (a : ℝ) (ha : 0 < a) (s : ℝ) (u : (numberPower s).domain) :
    numberPower s ⟨dilation a ha u.val, (dilation_mem_numberPower_iff a ha s u.val).mpr u.property⟩ =
      dilation a ha (numberPower s u) := by
  apply lp.ext
  funext n
  simp only [numberPower_apply, dilation_apply, map_smul]

end Fock
