module

public import StrongCoupling.Fock.Occupation.Basis
public import MathPhys.QFT.Fock.NumberCoordinates

/-!
# The square-root number domain in occupation coordinates

The finite occupation span is dense in the graph norm of N^(1/2).
The complete coordinates are those of `numberEmbedding`. An occupation
with r particles is multiplied by √(r+1) in these coordinates.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped InnerProductSpace BigOperators ENNReal
namespace Fock
variable {J : Type*}

/-- Shifted number weight of a finite occupation. -/
def occupationNumberGraphWeight (m : J →₀ ℕ) : ℝ :=
  numberWeight (m.sum (fun _ k => k))

/-- Complete number-form coordinates of the occupation vector. -/
def occupationNumberGraphVector (b : HilbertBasis J ℂ OneParticleSpace) (m : J →₀ ℕ) : Space :=
  (occupationNumberGraphWeight m : ℂ) • occupationFockVector b m

theorem numberEmbedding_occupationNumberGraphVector (b : HilbertBasis J ℂ OneParticleSpace)
    (m : J →₀ ℕ) :
    numberEmbedding (occupationNumberGraphVector b m) = occupationFockVector b m := by
  let r := m.sum (fun _ k => k)
  let p : OccupationSectorIndex J r := ⟨m, rfl⟩
  change numberEmbedding ((numberWeight r : ℂ) • lp.single 2 r (occupationSectorVector b r p)) =
    lp.single 2 r (occupationSectorVector b r p)
  apply lp.ext
  funext n
  rw [numberEmbedding_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases hn : n = r
  · subst n
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (numberWeight_pos r).ne',
      Complex.ofReal_one, one_smul]
  · rw [lp.single_apply_ne _ _ _ hn, smul_zero, smul_zero]

private lemma occupationNumberWeight_ne_zero (m : J →₀ ℕ) :
    (occupationNumberGraphWeight m : ℂ) ≠ 0 := by
  exact_mod_cast (numberWeight_pos (m.sum (fun _ k => k))).ne'

/-- The occupation expansion converges in the complete number-form coordinates. -/
theorem occupationNumberGraph_hasSum (b : HilbertBasis J ℂ OneParticleSpace) (u : Space) :
    HasSum (fun m : J →₀ ℕ =>
      ((occupationFockHilbertBasis b).repr u m / (occupationNumberGraphWeight m : ℂ)) •
        occupationNumberGraphVector b m) u := by
  have h := (occupationFockHilbertBasis b).hasSum_repr u
  simp only [occupationNumberGraphVector, smul_smul,
    div_mul_cancel₀ _ (occupationNumberWeight_ne_zero _)]
  simpa only [occupationFockHilbertBasis_apply] using h

/-- Square-root number action on the entire maximal domain. -/
theorem numberRoot_occupation_coordinate (b : HilbertBasis J ℂ OneParticleSpace)
    (u : (numberPower (1 / 2)).domain) (m : J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr (numberPower (1 / 2) u) m =
      (((m.sum (fun _ k => k) : ℕ) : ℝ)^(1/2 : ℝ) : ℝ) *
        (occupationFockHilbertBasis b).repr u.val m := by
  rw [(occupationFockHilbertBasis b).repr_apply_apply,
    (occupationFockHilbertBasis b).repr_apply_apply,occupationFockHilbertBasis_apply]
  change ⟪lp.single 2 (m.sum (fun _ k => k)) (occupationSectorVector b _ ⟨m,rfl⟩),numberPower (1 / 2) u⟫_ℂ =
    _ * ⟪lp.single 2 (m.sum (fun _ k => k)) (occupationSectorVector b _ ⟨m,rfl⟩),u.val⟫_ℂ
  rw [lp.inner_single_left,lp.inner_single_left,numberPower_apply,inner_smul_right]

theorem occupationNumberGraph_span_dense (b : HilbertBasis J ℂ OneParticleSpace) :
    Dense (Submodule.span ℂ (Set.range (occupationNumberGraphVector b)) : Set Space) := by
  intro u
  apply mem_closure_of_tendsto (occupationNumberGraph_hasSum b u)
  apply Filter.Eventually.of_forall
  intro s
  exact Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self m)))

lemma occupationFockVector_at_sector (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) :
    occupationFockVector b m.val = lp.single 2 r (occupationSectorVector b r m) := by
  obtain ⟨m,hm⟩ := m
  subst r
  rfl

lemma occupation_coordinate_sector (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) (u : Space) :
    (occupationFockHilbertBasis b).repr u m.val = ⟪occupationSectorVector b r m,u r⟫_ℂ := by
  rw [(occupationFockHilbertBasis b).repr_apply_apply,occupationFockHilbertBasis_apply,
    occupationFockVector_at_sector b r m,lp.inner_single_left]

private lemma halfNumber_norm_sq (k : ℕ) (z : ℂ) :
    ‖(((k : ℝ)^(1/2 : ℝ) : ℝ) : ℂ)*z‖^2 = (k : ℝ)*‖z‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),mul_pow,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma occupation_memℓp_two_iff (z : (J →₀ ℕ) → ℂ) :
    Memℓp z 2 ↔ Summable (fun m => ‖z m‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f := z)

/-- Sector and occupation descriptions agree on the whole square-root number domain. -/
theorem numberRoot_domain_occupation_iff (b : HilbertBasis J ℂ OneParticleSpace)
    (u : Space) :
    u ∈ (numberPower (1 / 2)).domain ↔
      Summable (fun m : J →₀ ℕ => ((m.sum (fun _ k => k) : ℕ) : ℝ)*‖(occupationFockHilbertBasis b).repr u m‖^2) := by
  constructor
  · intro hu
    have hs := (occupation_memℓp_two_iff _).1
      (lp.memℓp ((occupationFockHilbertBasis b).repr (numberPower (1 / 2) ⟨u,hu⟩)))
    simpa only [numberRoot_occupation_coordinate,halfNumber_norm_sq] using hs
  · intro hu
    let a : lp (fun _ : J →₀ ℕ => ℂ) 2 :=
      ⟨fun m => ((((m.sum (fun _ k => k) : ℕ) : ℝ)^(1/2 : ℝ) : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u m,
        (occupation_memℓp_two_iff _).2 (by simpa only [halfNumber_norm_sq] using hu)⟩
    let v := (occupationFockHilbertBasis b).repr.symm a
    have hv (r : ℕ) : v r = (((r : ℝ)^(1/2 : ℝ) : ℝ) : ℂ) • u r := by
      have hz : v r - (((r : ℝ)^(1/2 : ℝ) : ℝ) : ℂ) • u r = 0 := by
        apply occupationSectorVector_total b r
        intro m
        rw [inner_sub_right,inner_smul_right]
        have he : (occupationFockHilbertBasis b).repr v m.val =
            ((((m.val.sum (fun _ k => k) : ℕ) : ℝ)^(1/2 : ℝ) : ℝ) : ℂ) *
              (occupationFockHilbertBasis b).repr u m.val := by
          change (occupationFockHilbertBasis b).repr ((occupationFockHilbertBasis b).repr.symm a) m.val = _
          rw [LinearIsometryEquiv.apply_symm_apply]
        rw [occupation_coordinate_sector b r m,occupation_coordinate_sector b r m,m.property] at he
        exact sub_eq_zero.2 he
      exact sub_eq_zero.1 hz
    rw [numberRoot_domain_iff]
    have hs := (lp.memℓp_two_iff_sq _).1 (lp.memℓp v)
    apply hs.congr
    intro r
    rw [hv,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),mul_pow,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg _)]

end Fock

end
