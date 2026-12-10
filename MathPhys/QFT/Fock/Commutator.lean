module

public import MathPhys.QFT.Fock.Field

/-!
# Weak field commutators with additive momentum symbols

An additive real symbol satisfies `aₙ₊₁(k)=aₙ(k_tail)+b(k₀)`.
For `f=b*g ∈ L²`, the weak commutator of its sector multiplier with
`a†(g)-a(g)` is the field `a†(f)+a(f)`.
Only the separate number-root and multiplier domains are required: the
multiplier output need not belong to the number-root domain. In particular,
the result applies to a component of total field momentum minus a constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

/-- A Fock vector has the prescribed real multiplier action in every sector. -/
def HasSectorAction (a : ∀ n, Configuration n → ℝ) (u du : Space) : Prop :=
  ∀ n, sectorEmbedding n (du n) =ᵐ[sectorMeasure n]
    fun k => (a n k : ℂ) • sectorEmbedding n (u n) k

section Sector

variable (a : ∀ n, Configuration n → ℝ) (b : Momentum → ℝ)
  (ha : ∀ n (k : Configuration (n + 1)),
    a (n + 1) k = a n (fun i => k i.succ) + b (k 0))
  (f g : OneParticleSpace)
  (hfg : (f : Momentum → ℂ) =ᵐ[volume] fun k => (b k : ℂ) * g k)

include ha hfg

/-- The adjacent-sector identity underlying the weak commutator. -/
theorem creationSector_commutator (n : ℕ) (u du : Sector n) (v dv : Sector (n + 1))
    (hu : sectorEmbedding n du =ᵐ[sectorMeasure n]
      fun k => (a n k : ℂ) • sectorEmbedding n u k)
    (hv : sectorEmbedding (n + 1) dv =ᵐ[sectorMeasure (n + 1)]
      fun k => (a (n + 1) k : ℂ) • sectorEmbedding (n + 1) v k) :
    ⟪creationSector g n u, dv⟫_ℂ - ⟪du, annihilationSector g n v⟫_ℂ =
      ⟪creationSector f n u, v⟫_ℂ := by
  rw [← creationSector_pairing g n du v, creationSector_pairing_integral,
    creationSector_pairing_integral, creationSector_pairing_integral, ← mul_sub,
    ← integral_sub (creationSector_pairing_integrable g n u dv)
      (creationSector_pairing_integrable g n du v)]
  congr 1
  apply integral_congr_ae
  have hf' := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae hfg)
  have hu' := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae hu)
  filter_upwards [hf', hu', hv] with k hf hk hvk
  simp only [splitCoordinates_apply, Fin.succAbove_zero] at hf hk
  rw [hf, hk, hvk]
  simp only [inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal,
    ha, Complex.ofReal_add]
  ring

end Sector

private theorem creation_pairing_tsum (f : OneParticleSpace) (u : NumberRoot) (v : Space) :
    ⟪creationOnRoot f u, v⟫_ℂ =
      ∑' n, ⟪creationSector f n ((u : Space) n), v (n + 1)⟫_ℂ := by
  have h := lp.summable_inner (𝕜 := ℂ) (creationOnRoot f u) v
  rw [lp.inner_eq_tsum, h.tsum_eq_zero_add, creationOnRoot_zero, inner_zero_left, zero_add]
  rfl

section FockSpace

variable (a : ∀ n, Configuration n → ℝ) (b : Momentum → ℝ)
  (ha : ∀ n (k : Configuration (n + 1)),
    a (n + 1) k = a n (fun i => k i.succ) + b (k 0))
  (f g : OneParticleSpace)
  (hfg : (f : Momentum → ℂ) =ᵐ[volume] fun k => (b k : ℂ) * g k)
  (u v : NumberRoot) (du dv : Space)
  (hu : HasSectorAction a u du) (hv : HasSectorAction a v dv)

include ha hfg hu hv

/-- Weak creation commutator without a mixed number-momentum domain assumption. -/
theorem creation_commutator :
    ⟪creationOnRoot g u, dv⟫_ℂ - ⟪du, annihilationOnRoot g v⟫_ℂ =
      ⟪creationOnRoot f u, (v : Space)⟫_ℂ := by
  have hsum : Summable (fun n => ⟪creationOnRoot g u n, dv n⟫_ℂ) :=
    lp.summable_inner (𝕜 := ℂ) (creationOnRoot g u) dv
  have h₁ : Summable (fun n => ⟪creationOnRoot g u (n + 1), dv (n + 1)⟫_ℂ) :=
    (summable_nat_add_iff 1).mpr hsum
  simp only [creationOnRoot_succ] at h₁
  have h₂ := lp.summable_inner (𝕜 := ℂ) du (annihilationOnRoot g v)
  rw [creation_pairing_tsum, lp.inner_eq_tsum, ← h₁.tsum_sub h₂, creation_pairing_tsum]
  apply tsum_congr
  intro n
  exact creationSector_commutator a b ha f g hfg n
    ((u : Space) n) (du n) ((v : Space) (n + 1)) (dv (n + 1)) (hu n) (hv (n + 1))

/-- The weak commutator of an additive real multiplier with the skew field. -/
theorem field_commutator :
    ⟪du, skewField g v⟫_ℂ + ⟪skewField g u, dv⟫_ℂ =
      ⟪(u : Space), field f v⟫_ℂ := by
  have h₁ := creation_commutator a b ha f g hfg u v du dv hu hv
  have h₂ := congrArg (starRingEnd ℂ)
    (creation_commutator a b ha f g hfg v u dv du hv hu)
  simp only [map_sub, inner_conj_symm] at h₂
  rw [skewField_apply, skewField_apply, field_apply, inner_sub_right, inner_sub_left,
    inner_add_right, ← creationOnRoot_pairing f u v]
  linear_combination h₁ + h₂

end FockSpace

end Fock
