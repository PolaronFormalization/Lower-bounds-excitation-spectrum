module

public import MathPhys.QFT.Fock.Translation
public import MathPhys.QFT.Fock.Field

/-!
# Translation covariance of fields

Field translation preserves the square-root number domain and conjugates
creation and annihilation by `f` to the corresponding operators with
coefficient `exp(i x · k) f(k)`. Thus the position phase `exp(-i x · k)`
disappears under the gauge `exp(i x · Pf)`. The covariance identity is
proved from the exact adjacent-sector integral pairing.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Fock

/-- The one-particle factor in field translation. -/
def modulationPhase (x k : Momentum) : ℂ := Complex.exp ((⟪x, k⟫_ℝ : ℂ) * Complex.I)

@[simp] theorem modulationPhase_norm (x k : Momentum) : ‖modulationPhase x k‖ = 1 := by
  simp [modulationPhase, Complex.norm_exp]

theorem modulationPhase_measurable (x : Momentum) : Measurable (modulationPhase x) := by
  exact (show Continuous (modulationPhase x) by unfold modulationPhase; fun_prop).measurable

/-- Multiplication of a one-particle coefficient by `exp(i x · k)`. -/
def modulate (x : Momentum) : OneParticleSpace →L[ℂ] OneParticleSpace :=
  MathPhys.L2.boundedMultiplier (modulationPhase x) (modulationPhase_measurable x)
    (Eventually.of_forall (fun k => (modulationPhase_norm x k).le))

theorem modulate_ae (x : Momentum) (f : OneParticleSpace) :
    modulate x f =ᵐ[volume] fun k => modulationPhase x k * f k :=
  (MathPhys.L2.boundedMultiplier_ae _ _ _ f).symm

@[simp] theorem modulate_norm (x : Momentum) (f : OneParticleSpace) : ‖modulate x f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ), MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [modulate_ae x f] with k hk
  rw [hk, norm_mul, modulationPhase_norm, one_mul]

@[simp] theorem modulate_zero (f : OneParticleSpace) : modulate 0 f = f := by
  apply Lp.ext
  filter_upwards [modulate_ae 0 f] with k hk
  simpa [modulationPhase] using hk

theorem modulate_add (x y : Momentum) (f : OneParticleSpace) :
    modulate (x + y) f = modulate x (modulate y f) := by
  apply Lp.ext
  filter_upwards [modulate_ae (x + y) f, modulate_ae x (modulate y f), modulate_ae y f]
    with k hxy hx hy
  rw [hxy, hx, hy]
  simp only [modulationPhase, inner_add_left, Complex.ofReal_add, add_mul,
    Complex.exp_add, mul_assoc]

theorem translationPhase_succ (x : Momentum) (n : ℕ) (k : Configuration (n + 1)) :
    translationPhase x (n + 1) k =
      modulationPhase x (k 0) * translationPhase x n (fun i => k i.succ) := by
  rw [translationPhase, sectorMomentum_succ, inner_add_right, Complex.ofReal_add,
    add_mul, Complex.exp_add, mul_comm]
  rfl

theorem translationSector_inner (x : Momentum) (n : ℕ) (u v : Sector n) :
    ⟪translationSector x n u, translationSector x n v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (translationSector x n)).mp
    (translationSector_norm x n) u v

/-- Translation preserves the adjacent-sector creation pairing with its translated coefficient. -/
theorem creationSector_translation_pairing (x : Momentum) (f : OneParticleSpace)
    (n : ℕ) (u : Sector n) (v : Sector (n + 1)) :
    ⟪creationSector (modulate x f) n (translationSector x n u),
      translationSector x (n + 1) v⟫_ℂ = ⟪creationSector f n u, v⟫_ℂ := by
  rw [creationSector_pairing_integral, creationSector_pairing_integral]
  congr 1
  apply integral_congr_ae
  have hf := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae (modulate_ae x f))
  have hu := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae (translationSector_ae x n u))
  filter_upwards [hf, hu, translationSector_ae x (n + 1) v] with k hf hu hv
  simp only [splitCoordinates_apply, Fin.succAbove_zero] at hf hu
  rw [hf, ← hu, ← hv]
  have he : (modulationPhase x (k 0) * f (k 0)) •
      (translationPhase x n (fun i => k i.succ) • sectorEmbedding n u (fun i => k i.succ)) =
      translationPhase x (n + 1) k • (f (k 0) • sectorEmbedding n u (fun i => k i.succ)) := by
    rw [translationPhase_succ]
    simp only [smul_smul]
    congr 1
    ring
  rw [he, inner_smul_left, inner_smul_right, ← mul_assoc]
  have hp : (starRingEnd ℂ) (translationPhase x (n + 1) k) *
      translationPhase x (n + 1) k = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      translationPhase_norm]
    norm_num
  rw [hp, one_mul]

/-- Translation intertwines the actual sector creation maps. -/
theorem translationSector_creation (x : Momentum) (f : OneParticleSpace)
    (n : ℕ) (u : Sector n) :
    translationSector x (n + 1) (creationSector f n u) =
      creationSector (modulate x f) n (translationSector x n u) := by
  apply ext_inner_right ℂ
  intro v
  have hv : translationSector x (n + 1) (translationSector (-x) (n + 1) v) = v := by
    rw [← translationSector_add, add_neg_cancel, translationSector_zero]
  rw [← hv, translationSector_inner, creationSector_translation_pairing]

/-- The annihilation covariance follows from the sector adjoint pairing. -/
theorem translationSector_annihilation (x : Momentum) (f : OneParticleSpace)
    (n : ℕ) (v : Sector (n + 1)) :
    translationSector x n (annihilationSector f n v) =
      annihilationSector (modulate x f) n (translationSector x (n + 1) v) := by
  apply ext_inner_left ℂ
  intro u
  have hu : translationSector x n (translationSector (-x) n u) = u := by
    rw [← translationSector_add, add_neg_cancel, translationSector_zero]
  rw [← hu, translationSector_inner, ← creationSector_pairing f n _ v,
    ← creationSector_pairing (modulate x f) n _ (translationSector x (n + 1) v),
    creationSector_translation_pairing]

/-- Translation preserves exactly the number-root domain. -/
theorem translation_mem_numberRoot_iff (x : Momentum) (u : Space) :
    translation x u ∈ (numberPower (1 / 2)).domain ↔ u ∈ (numberPower (1 / 2)).domain := by
  rw [numberRoot_domain_iff, numberRoot_domain_iff]
  simp only [translation_apply, translationSector_norm]

/-- Translation acting on the common field domain. -/
def translationRoot (x : Momentum) : NumberRoot →ₗ[ℂ] NumberRoot where
  toFun := fun u => ⟨translation x u, (translation_mem_numberRoot_iff x u).mpr u.property⟩
  map_add' := fun u v => Subtype.ext (map_add (translation x) (u : Space) (v : Space))
  map_smul' := fun c u => Subtype.ext (map_smul (translation x) c (u : Space))

@[simp] theorem translationRoot_coe (x : Momentum) (u : NumberRoot) :
    (translationRoot x u : Space) = translation x u := rfl

/-- Translation commutes with the number-root action on its exact domain. -/
theorem translationRoot_number (x : Momentum) (u : NumberRoot) :
    numberPower (1 / 2) (translationRoot x u) = translation x (numberPower (1 / 2) u) := by
  apply lp.ext
  funext n
  simp only [numberRoot_apply, translationRoot_coe, translation_apply, map_smul]

theorem translation_creation (x : Momentum) (f : OneParticleSpace) (u : NumberRoot) :
    translation x (creationOnRoot f u) = creationOnRoot (modulate x f) (translationRoot x u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [translation_apply, creationOnRoot_zero, map_zero]
  | succ n =>
    simp only [translation_apply, creationOnRoot_succ, translationRoot_coe]
    exact translationSector_creation x f n ((u : Space) n)

theorem translation_annihilation (x : Momentum) (f : OneParticleSpace) (u : NumberRoot) :
    translation x (annihilationOnRoot f u) =
      annihilationOnRoot (modulate x f) (translationRoot x u) := by
  apply lp.ext
  funext n
  simp only [translation_apply, annihilationOnRoot_apply, translationRoot_coe]
  exact translationSector_annihilation x f n ((u : Space) (n + 1))

/-- Exact covariance of the field on its common number-root domain. -/
theorem translation_field (x : Momentum) (f : OneParticleSpace) (u : NumberRoot) :
    translation x (field f u) = field (modulate x f) (translationRoot x u) := by
  change translation x (creationOnRoot f u + annihilationOnRoot f u) =
    creationOnRoot (modulate x f) (translationRoot x u) +
      annihilationOnRoot (modulate x f) (translationRoot x u)
  rw [map_add, translation_creation, translation_annihilation]

/-- The negative position phase cancels under the positive field translation. -/
theorem translation_field_phase (x : Momentum) (f : OneParticleSpace) (u : NumberRoot) :
    translation x (field (modulate (-x) f) u) = field f (translationRoot x u) := by
  rw [translation_field, ← modulate_add, add_neg_cancel, modulate_zero]

end Fock
