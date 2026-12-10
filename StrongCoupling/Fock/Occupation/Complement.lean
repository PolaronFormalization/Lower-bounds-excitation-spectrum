module

public import StrongCoupling.Fock.Occupation.Factorization

/-!
# The number form on complementary modes

Full Fock space coefficients on the complementary factor vanish outside
the zero-left block. Its number-form domain is therefore determined by
the remaining occupation count.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace BigOperators ENNReal Classical
namespace Fock
variable {J : Type*} {d : ℕ}

def complementOccupationIndex (q : J →₀ ℕ) : Fin d ⊕ J →₀ ℕ :=
  (finiteModeOccupationEquiv d J).symm (0,q)

lemma complementOccupationIndex_injective :
    Function.Injective (complementOccupationIndex (d := d) (J := J)) := by
  intro q q' h
  have hh := congrArg (finiteModeOccupationEquiv d J) h
  simpa only [complementOccupationIndex,Equiv.apply_symm_apply,Prod.mk.injEq,true_and] using hh

lemma complementOccupationIndex_range (m : Fin d ⊕ J →₀ ℕ) :
    m ∈ Set.range (complementOccupationIndex (d := d)) ↔ (finiteModeOccupationEquiv d J m).1 = 0 := by
  constructor
  · rintro ⟨q,rfl⟩
    simp only [complementOccupationIndex,Equiv.apply_symm_apply]
  · intro h
    refine ⟨(finiteModeOccupationEquiv d J m).2,?_⟩
    change (finiteModeOccupationEquiv d J).symm (0,(finiteModeOccupationEquiv d J m).2) = m
    rw [← h,Prod.mk.eta,Equiv.symm_apply_apply]

lemma complementOccupationCoordinates_embedding (b : HilbertBasis (Fin d ⊕ J) ℂ OneParticleSpace)
    (u : complementOccupationFock b) :
    finiteModeBlockMap b 0 (complementOccupationCoordinates b u) = u.val := by
  have hh := congrArg Subtype.val ((finiteModeBlockMap b 0).equivRange.apply_symm_apply u)
  exact hh

lemma finiteModeFockFactorization_right (b : HilbertBasis (Fin d ⊕ J) ℂ OneParticleSpace)
    (u : complementOccupationFock b) :
    finiteModeFockFactorization b u.val = lp.single 2 0 u := by
  apply (finiteModeFockFactorization b).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  change _ = (finiteModeOccupationHilbertSum b).linearIsometryEquiv.symm _
  rw [IsHilbertSum.linearIsometryEquiv_symm_apply_single]
  exact (complementOccupationCoordinates_embedding b u).symm

/-- The coefficients vanish outside the zero-left block. On that block
they are the complementary coordinates. -/
theorem complementOccupation_coefficient (b : HilbertBasis (Fin d ⊕ J) ℂ OneParticleSpace)
    (u : complementOccupationFock b) (m : Fin d ⊕ J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr u.val m =
      if (finiteModeOccupationEquiv d J m).1 = 0 then
        complementOccupationCoordinates b u (finiteModeOccupationEquiv d J m).2 else 0 := by
  let p := (finiteModeOccupationEquiv d J m).1
  let q := (finiteModeOccupationEquiv d J m).2
  have hb : finiteModeFockFactorization b (occupationFockVector b m) =
      lp.single 2 p ((complementOccupationCoordinates b).symm (lp.single 2 q 1)) := by
    have h := finiteModeFockFactorization_basis b p q
    simpa only [finiteModeBlockFamily,p,q,Prod.mk.eta,Equiv.symm_apply_apply] using h
  rw [(occupationFockHilbertBasis b).repr_apply_apply,occupationFockHilbertBasis_apply,
    ← (finiteModeFockFactorization b).inner_map_map,hb,finiteModeFockFactorization_right,lp.inner_single_left]
  change _ = if p = 0 then complementOccupationCoordinates b u q else 0
  by_cases hp : p = 0
  · rw [hp,lp.single_apply_self,ite_eq_left rfl,
      ← (complementOccupationCoordinates b).inner_map_map,LinearIsometryEquiv.apply_symm_apply,
      lp.inner_single_left]
    simp
  · rw [lp.single_apply_ne _ _ _ hp,inner_zero_right,ite_eq_right hp]

lemma complementOccupation_coefficient_index (b : HilbertBasis (Fin d ⊕ J) ℂ OneParticleSpace)
    (u : complementOccupationFock b) (q : J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr u.val (complementOccupationIndex (d := d) q) =
      complementOccupationCoordinates b u q := by
  rw [complementOccupation_coefficient]
  simp only [complementOccupationIndex,Equiv.apply_symm_apply,ite_true]

lemma complementOccupationIndex_particle_number (q : J →₀ ℕ) :
    (complementOccupationIndex (d := d) q).sum (fun _ k => k) = q.sum (fun _ k => k) := by
  simpa only [complementOccupationIndex,Pi.zero_apply,Finset.sum_const_zero,zero_add] using
    finiteModeOccupation_particle_number (0 : Fin d → ℕ) q

/-- Parseval for the square-root number operator. -/
theorem occupationNumberHalf_hasSum {K : Type*} (b : HilbertBasis K ℂ OneParticleSpace)
    (u : (numberPower (1 / 2)).domain) :
    HasSum (fun m : K →₀ ℕ => ((m.sum (fun _ k => k) : ℕ) : ℝ)*‖(occupationFockHilbertBasis b).repr u.val m‖^2)
      (‖numberPower (1 / 2) u‖^2) := by
  have hs : HasSum (fun m => ‖(occupationFockHilbertBasis b).repr (numberPower (1 / 2) u) m‖^2)
      (‖numberPower (1 / 2) u‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,(occupationFockHilbertBasis b).repr.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        ((occupationFockHilbertBasis b).repr (numberPower (1 / 2) u))
  have ht (m : K →₀ ℕ) : ‖(occupationFockHilbertBasis b).repr (numberPower (1 / 2) u) m‖^2 =
      ((m.sum (fun _ k => k) : ℕ) : ℝ)*‖(occupationFockHilbertBasis b).repr u.val m‖^2 := by
    rw [numberRoot_occupation_coordinate,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),mul_pow,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [ht] using hs

private lemma complement_number_weight_zero (b : HilbertBasis (Fin d ⊕ J) ℂ OneParticleSpace)
    (u : complementOccupationFock b) (m : Fin d ⊕ J →₀ ℕ)
    (hm : m ∉ Set.range (complementOccupationIndex (d := d))) :
    ((m.sum (fun _ k => k) : ℕ) : ℝ)*‖(occupationFockHilbertBasis b).repr u.val m‖^2 = 0 := by
  have hp : (finiteModeOccupationEquiv d J m).1 ≠ 0 :=
    fun h => hm ((complementOccupationIndex_range m).2 h)
  rw [complementOccupation_coefficient,ite_eq_right hp]
  simp

theorem complementNumberHalf_domain_iff (b : HilbertBasis (Fin d ⊕ J) ℂ OneParticleSpace)
    (u : complementOccupationFock b) :
    u.val ∈ (numberPower (1 / 2)).domain ↔
      Summable (fun q : J →₀ ℕ => ((q.sum (fun _ k => k) : ℕ) : ℝ)*‖complementOccupationCoordinates b u q‖^2) := by
  rw [numberRoot_domain_occupation_iff b]
  have hh := complementOccupationIndex_injective (d := d) (J := J) |>.summable_iff
    (complement_number_weight_zero b u)
  simpa only [Function.comp_def,complementOccupationIndex_particle_number,
    complementOccupation_coefficient_index] using hh.symm

/-- The number-form value on the complementary factor. -/
theorem complementNumberHalf_hasSum (b : HilbertBasis (Fin d ⊕ J) ℂ OneParticleSpace)
    (u : complementOccupationFock b) (hu : u.val ∈ (numberPower (1 / 2)).domain) :
    HasSum (fun q : J →₀ ℕ => ((q.sum (fun _ k => k) : ℕ) : ℝ)*‖complementOccupationCoordinates b u q‖^2)
      (‖numberPower (1 / 2) ⟨u.val,hu⟩‖^2) := by
  have hh := (complementOccupationIndex_injective (d := d) (J := J)).hasSum_iff
    (a := ‖numberPower (1 / 2) ⟨u.val,hu⟩‖^2) (complement_number_weight_zero b u)
  have hs := hh.2 (occupationNumberHalf_hasSum b ⟨u.val,hu⟩)
  simpa only [Function.comp_def,complementOccupationIndex_particle_number,
    complementOccupation_coefficient_index] using hs

end Fock

end
