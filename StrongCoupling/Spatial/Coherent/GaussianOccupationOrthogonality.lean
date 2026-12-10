import StrongCoupling.Spatial.Coherent.ComplexGaussianMonomials

/-!
# Gaussian Occupation Orthogonality
-/

section

/-! Finite Gaussian occupation weights and their radial moments. The recurrence
expands one factor of the squared radius and shifts one occupation index. -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

def gaussianOccupationWeight (n : ℕ) (z : ℂ) : ℝ :=
  Real.exp (-‖z‖^2)*‖z‖^(2*n)/(n.factorial:ℝ)

theorem gaussianOccupationWeight_integrable (n : ℕ) :
    Integrable (gaussianOccupationWeight n) :=
  (integrable_complex_gaussian_norm_pow n).div_const _

theorem integral_gaussianOccupationWeight (n : ℕ) :
    (∫ z : ℂ, gaussianOccupationWeight n z) = Real.pi := by
  unfold gaussianOccupationWeight
  rw [integral_div,integral_complex_gaussian_norm_pow]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

theorem gaussianOccupationWeight_succ (n : ℕ) (z : ℂ) :
    ‖z‖^2 * gaussianOccupationWeight n z =
      (n+1:ℕ) * gaussianOccupationWeight (n+1) z := by
  unfold gaussianOccupationWeight
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [show 2*(n+1)=2*n+2 by omega,pow_add]
  field_simp

def finiteGaussianOccupationWeight {d : ℕ} (h : Fin d → ℕ) (w : Fin d → ℂ) : ℝ :=
  ∏ j, gaussianOccupationWeight (h j) (w j)

theorem finiteGaussianOccupationWeight_integrable {d : ℕ} (h : Fin d → ℕ) :
    Integrable (finiteGaussianOccupationWeight h) :=
  Integrable.fintype_prod (fun j => gaussianOccupationWeight_integrable (h j))

theorem integral_finiteGaussianOccupationWeight {d : ℕ} (h : Fin d → ℕ) :
    (∫ w : Fin d → ℂ, finiteGaussianOccupationWeight h w) = Real.pi^d := by
  unfold finiteGaussianOccupationWeight
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [integral_gaussianOccupationWeight,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem finiteGaussianOccupationWeight_shift {d : ℕ} (h : Fin d → ℕ)
    (w : Fin d → ℂ) (j : Fin d) :
    ‖w j‖^2 * finiteGaussianOccupationWeight h w =
      (h j+1:ℕ) * finiteGaussianOccupationWeight (Function.update h j (h j+1)) w := by
  classical
  have hp : (∏ k, gaussianOccupationWeight (h k) (w k)) =
      gaussianOccupationWeight (h j) (w j) *
        ∏ k ∈ Finset.univ.erase j, gaussianOccupationWeight (h k) (w k) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hq : (∏ k, gaussianOccupationWeight (Function.update h j (h j+1) k) (w k)) =
      gaussianOccupationWeight (h j+1) (w j) *
        ∏ k ∈ Finset.univ.erase j, gaussianOccupationWeight (h k) (w k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  unfold finiteGaussianOccupationWeight
  rw [hp,hq,← mul_assoc,gaussianOccupationWeight_succ]
  ring

def gaussianOccupationMass {d : ℕ} (h : Fin d → ℕ) : ℝ :=
  ∑ j, ((h j:ℝ)+1)

private theorem gaussianOccupationMass_shift {d : ℕ} (h : Fin d → ℕ) (j : Fin d) :
    gaussianOccupationMass (Function.update h j (h j+1)) = gaussianOccupationMass h + 1 := by
  classical
  have he : (fun k => ((Function.update h j (h j+1) k:ℕ):ℝ)+1) =
      Function.update (fun k => (h k:ℝ)+1) j ((h j:ℝ)+2) := by
    funext k
    by_cases hk : k=j
    · subst k; simp; ring
    · simp [Function.update_of_ne hk]
  unfold gaussianOccupationMass
  rw [he,Finset.sum_update_of_mem (Finset.mem_univ j)]
  rw [show (∑ k : Fin d, ((h k:ℝ)+1)) =
      ((h j:ℝ)+1) + ∑ k ∈ Finset.univ.erase j, ((h k:ℝ)+1) from
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

def finiteGaussianRadialWeight {d : ℕ} (m : ℕ) (h : Fin d → ℕ)
    (w : Fin d → ℂ) : ℝ :=
  (∑ j, ‖w j‖^2)^m * finiteGaussianOccupationWeight h w

private theorem finiteGaussianRadialWeight_succ {d : ℕ} (m : ℕ) (h : Fin d → ℕ)
    (w : Fin d → ℂ) :
    finiteGaussianRadialWeight (m+1) h w =
      ∑ j, (h j+1:ℕ) * finiteGaussianRadialWeight m (Function.update h j (h j+1)) w := by
  unfold finiteGaussianRadialWeight
  rw [pow_succ, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [finiteGaussianOccupationWeight_shift]
  ring

/-- All finite radial moments, with their integrability proved simultaneously.
The product is valid also in dimension zero, including the vacuum convention. -/
theorem finiteGaussianRadialWeight_moments (m : ℕ) {d : ℕ} (h : Fin d → ℕ) :
    Integrable (finiteGaussianRadialWeight m h) ∧
      (∫ w : Fin d → ℂ, finiteGaussianRadialWeight m h w) =
        Real.pi^d * ∏ l ∈ Finset.range m, (gaussianOccupationMass h + l) := by
  classical
  induction m generalizing h with
  | zero =>
    have he : finiteGaussianRadialWeight 0 h = finiteGaussianOccupationWeight h := by
      funext w
      simp [finiteGaussianRadialWeight]
    rw [he]
    simpa using
      And.intro (finiteGaussianOccupationWeight_integrable h)
        (integral_finiteGaussianOccupationWeight h)
  | succ m ih =>
    have he : finiteGaussianRadialWeight (m+1) h =
        fun w => ∑ j, (h j+1:ℕ) * finiteGaussianRadialWeight m
          (Function.update h j (h j+1)) w := funext (finiteGaussianRadialWeight_succ m h)
    have hi (j : Fin d) : Integrable (fun w : Fin d → ℂ =>
        (h j+1:ℕ) * finiteGaussianRadialWeight m (Function.update h j (h j+1)) w) :=
      (ih (Function.update h j (h j+1))).1.const_mul _
    rw [he]
    refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp_rw [integral_const_mul, (ih _).2, gaussianOccupationMass_shift]
    rw [← Finset.sum_mul]
    have hs : (∑ j : Fin d, ((h j+1:ℕ):ℝ)) = gaussianOccupationMass h := by
      simp [gaussianOccupationMass]
    rw [hs,Finset.prod_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    have hp : (∏ l ∈ Finset.range m, (gaussianOccupationMass h+1+l)) =
        ∏ l ∈ Finset.range m, (gaussianOccupationMass h+(l+1)) := by
      apply Finset.prod_congr rfl
      intro l _
      ring
    rw [hp]
    ring

theorem gaussianOccupationMass_eq {d : ℕ} (h : Fin d → ℕ) :
    gaussianOccupationMass h = ((∑ j, h j)+d:ℕ) := by
  simp [gaussianOccupationMass,Finset.sum_add_distrib]

/-- The product weight is exactly the manuscript Gaussian density, with no
change of the finite-dimensional volume or factorial normalization. -/
theorem finiteGaussianOccupationWeight_eq {d : ℕ} (h : Fin d → ℕ) (w : Fin d → ℂ) :
    finiteGaussianOccupationWeight h w =
      Real.exp (-(∑ j, ‖w j‖^2)) * ∏ j, (‖w j‖^(2*h j)/(h j).factorial) := by
  unfold finiteGaussianOccupationWeight gaussianOccupationWeight
  simp_rw [mul_div_assoc]
  rw [Finset.prod_mul_distrib,← Real.exp_sum,Finset.sum_neg_distrib]

/-- Exact normalized radial factorial formula on complex product volume. -/
theorem normalized_integral_finiteGaussianRadialWeight (m : ℕ) {d : ℕ}
    (h : Fin d → ℕ) :
    (Real.pi^d)⁻¹ * (∫ w : Fin d → ℂ,
      Real.exp (-(∑ j, ‖w j‖^2)) * (∑ j, ‖w j‖^2)^m *
        ∏ j, (‖w j‖^(2*h j)/(h j).factorial)) =
      ∏ l ∈ Finset.range m, ((((∑ j, h j)+d:ℕ):ℝ) + l) := by
  have he : (fun w : Fin d → ℂ =>
      Real.exp (-(∑ j, ‖w j‖^2)) * (∑ j, ‖w j‖^2)^m *
        ∏ j, (‖w j‖^(2*h j)/(h j).factorial)) = finiteGaussianRadialWeight m h := by
    funext w
    rw [finiteGaussianRadialWeight,finiteGaussianOccupationWeight_eq]
    ring
  rw [he,(finiteGaussianRadialWeight_moments m h).2,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d Real.pi_ne_zero),one_mul,gaussianOccupationMass_eq]

end Spatial.Analysis

end
end

section

/-! Weighted orthogonality for the finite occupation expansion. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Spatial.Analysis

def finiteGaussianMonomial {d : ℕ} (r s : Fin d → ℕ) (w : Fin d → ℂ) : ℂ :=
  ∏ j, complexGaussianMonomial (r j) (s j) (w j)

def radialGaussianMonomial {d : ℕ} (m : ℕ) (r s : Fin d → ℕ)
    (w : Fin d → ℂ) : ℂ :=
  ((∑ j, ‖w j‖^2):ℂ)^m * finiteGaussianMonomial r s w

private theorem complexGaussianMonomial_shift (r s : ℕ) (z : ℂ) :
    (‖z‖^2:ℂ) * complexGaussianMonomial r s z =
      complexGaussianMonomial (r+1) (s+1) z := by
  unfold complexGaussianMonomial
  rw [← Complex.mul_conj',pow_succ,pow_succ]
  ring

private theorem finiteGaussianMonomial_shift {d : ℕ} (r s : Fin d → ℕ)
    (w : Fin d → ℂ) (j : Fin d) :
    (‖w j‖^2:ℂ) * finiteGaussianMonomial r s w =
      finiteGaussianMonomial (Function.update r j (r j+1))
        (Function.update s j (s j+1)) w := by
  classical
  unfold finiteGaussianMonomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  rw [← mul_assoc,complexGaussianMonomial_shift]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
    Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private theorem radialGaussianMonomial_succ {d : ℕ} (m : ℕ) (r s : Fin d → ℕ)
    (w : Fin d → ℂ) :
    radialGaussianMonomial (m+1) r s w =
      ∑ j, radialGaussianMonomial m (Function.update r j (r j+1))
        (Function.update s j (s j+1)) w := by
  unfold radialGaussianMonomial
  rw [pow_succ,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [finiteGaussianMonomial_shift]

theorem radialGaussianMonomial_integrable (m : ℕ) {d : ℕ} (r s : Fin d → ℕ) :
    Integrable (radialGaussianMonomial m r s) := by
  classical
  induction m generalizing r s with
  | zero =>
    have he : radialGaussianMonomial 0 r s = finiteGaussianMonomial r s := by
      funext w
      simp [radialGaussianMonomial]
    rw [he]
    exact Integrable.fintype_prod (fun j => complexGaussianMonomial_integrable (r j) (s j))
  | succ m ih =>
    have he : radialGaussianMonomial (m+1) r s =
        fun w => ∑ j, radialGaussianMonomial m (Function.update r j (r j+1))
          (Function.update s j (s j+1)) w := funext (radialGaussianMonomial_succ m r s)
    rw [he]
    exact integrable_finsetSum _ (fun j _ => ih _ _)

private theorem occupation_shift_ne {d : ℕ} {r s : Fin d → ℕ} (hrs : r ≠ s)
    (j : Fin d) : Function.update r j (r j+1) ≠ Function.update s j (s j+1) := by
  intro he
  apply hrs
  funext k
  have hk := congrFun he k
  by_cases hkj : k=j
  · subst k
    simpa using hk
  · simpa [Function.update_of_ne hkj] using hk

/-- Radial weights preserve distinct occupation orthogonality. -/
theorem integral_radialGaussianMonomial_of_ne (m : ℕ) {d : ℕ}
    (r s : Fin d → ℕ) (hrs : r ≠ s) :
    (∫ w : Fin d → ℂ, radialGaussianMonomial m r s w) = 0 := by
  classical
  induction m generalizing r s with
  | zero =>
    have he : radialGaussianMonomial 0 r s = finiteGaussianMonomial r s := by
      funext w
      simp [radialGaussianMonomial]
    rw [he]
    unfold finiteGaussianMonomial
    rw [integral_fintype_prod_volume_eq_prod]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hrs
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [integral_complexGaussianMonomial,ite_eq_right hj]
  | succ m ih =>
    have he : radialGaussianMonomial (m+1) r s =
        fun w => ∑ j, radialGaussianMonomial m (Function.update r j (r j+1))
          (Function.update s j (s j+1)) w := funext (radialGaussianMonomial_succ m r s)
    rw [he,integral_finsetSum _ (fun j _ => radialGaussianMonomial_integrable m _ _)]
    apply Finset.sum_eq_zero
    intro j _
    exact ih _ _ (occupation_shift_ne hrs j)

/-- One-coordinate normalized coherent coefficient, conjugated in accordance
with the convention that the Hilbert inner product is linear in its second argument. -/
def gaussianOccupationAmplitude (n : ℕ) (z : ℂ) : ℂ :=
  (Real.exp (-‖z‖^2/2):ℂ) * (Real.sqrt (n.factorial:ℝ):ℂ)⁻¹ *
    (starRingEnd ℂ z)^n

private theorem gaussianOccupationAmplitude_pair (r s : ℕ) (z : ℂ) :
    starRingEnd ℂ (gaussianOccupationAmplitude r z) * gaussianOccupationAmplitude s z =
      ((Real.sqrt (r.factorial:ℝ):ℂ)⁻¹ * (Real.sqrt (s.factorial:ℝ):ℂ)⁻¹) *
        complexGaussianMonomial r s z := by
  have he : (Real.exp (-‖z‖^2/2):ℂ) * (Real.exp (-‖z‖^2/2):ℂ) =
      (Real.exp (-‖z‖^2):ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  unfold gaussianOccupationAmplitude complexGaussianMonomial
  simp only [map_mul,map_inv₀,map_pow,Complex.conj_ofReal,RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  calc
    _ = ((Real.sqrt (r.factorial:ℝ):ℂ)⁻¹ * (Real.sqrt (s.factorial:ℝ):ℂ)⁻¹) *
        ((Real.exp (-‖z‖^2/2):ℂ) * (Real.exp (-‖z‖^2/2):ℂ)) *
          z^r * (starRingEnd ℂ z)^s := by ring
    _ = _ := by rw [he]; ring

def finiteGaussianOccupationAmplitude {d : ℕ} (h : Fin d → ℕ)
    (w : Fin d → ℂ) : ℂ := ∏ j, gaussianOccupationAmplitude (h j) (w j)

private theorem finiteGaussianOccupationAmplitude_pair {d : ℕ} (r s : Fin d → ℕ)
    (w : Fin d → ℂ) :
    starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) *
        finiteGaussianOccupationAmplitude s w =
      (∏ j, ((Real.sqrt ((r j).factorial:ℝ):ℂ)⁻¹ *
        (Real.sqrt ((s j).factorial:ℝ):ℂ)⁻¹)) * finiteGaussianMonomial r s w := by
  unfold finiteGaussianOccupationAmplitude finiteGaussianMonomial
  rw [map_prod,← Finset.prod_mul_distrib]
  simp_rw [gaussianOccupationAmplitude_pair]
  rw [Finset.prod_mul_distrib]

/-- Exact weighted orthogonality, with the actual normalized coherent coefficients. -/
theorem integral_finiteGaussianOccupationAmplitude_pair_of_ne (m : ℕ) {d : ℕ}
    (r s : Fin d → ℕ) (hrs : r ≠ s) :
    (∫ w : Fin d → ℂ, ((∑ j, ‖w j‖^2):ℂ)^m *
      (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) *
        finiteGaussianOccupationAmplitude s w)) = 0 := by
  simp_rw [finiteGaussianOccupationAmplitude_pair]
  have he : (fun w : Fin d → ℂ => ((∑ j, ‖w j‖^2):ℂ)^m *
      ((∏ j, ((Real.sqrt ((r j).factorial:ℝ):ℂ)⁻¹ *
        (Real.sqrt ((s j).factorial:ℝ):ℂ)⁻¹)) * finiteGaussianMonomial r s w)) =
      fun w => (∏ j, ((Real.sqrt ((r j).factorial:ℝ):ℂ)⁻¹ *
        (Real.sqrt ((s j).factorial:ℝ):ℂ)⁻¹)) * radialGaussianMonomial m r s w := by
    funext w
    unfold radialGaussianMonomial
    ring
  rw [he,integral_const_mul,integral_radialGaussianMonomial_of_ne m r s hrs,mul_zero]

theorem gaussianOccupationAmplitude_norm_sq (n : ℕ) (z : ℂ) :
    ‖gaussianOccupationAmplitude n z‖^2 = gaussianOccupationWeight n z := by
  have he : Real.exp (-‖z‖^2/2)^2 = Real.exp (-‖z‖^2) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  unfold gaussianOccupationAmplitude gaussianOccupationWeight
  rw [norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.sqrt_nonneg _),RCLike.norm_conj,mul_pow,mul_pow,he,
    inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul]
  rw [show n*2=2*n by omega]
  ring

theorem finiteGaussianOccupationAmplitude_norm_sq {d : ℕ} (h : Fin d → ℕ)
    (w : Fin d → ℂ) :
    ‖finiteGaussianOccupationAmplitude h w‖^2 = finiteGaussianOccupationWeight h w := by
  unfold finiteGaussianOccupationAmplitude finiteGaussianOccupationWeight
  rw [norm_prod,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  exact gaussianOccupationAmplitude_norm_sq (h j) (w j)

theorem integral_finiteGaussianOccupationAmplitude_radial_norm_sq (m : ℕ) {d : ℕ}
    (h : Fin d → ℕ) :
    (∫ w : Fin d → ℂ, (∑ j, ‖w j‖^2)^m *
      ‖finiteGaussianOccupationAmplitude h w‖^2) =
        Real.pi^d * ∏ l ∈ Finset.range m, (gaussianOccupationMass h + l) := by
  simp_rw [finiteGaussianOccupationAmplitude_norm_sq]
  exact (finiteGaussianRadialWeight_moments m h).2

theorem finiteGaussianOccupationAmplitude_radial_norm_sq_integrable (m : ℕ) {d : ℕ}
    (h : Fin d → ℕ) :
    Integrable (fun w : Fin d → ℂ => (∑ j, ‖w j‖^2)^m *
      ‖finiteGaussianOccupationAmplitude h w‖^2) := by
  simp_rw [finiteGaussianOccupationAmplitude_norm_sq]
  exact (finiteGaussianRadialWeight_moments m h).1

end Spatial.Analysis

end
end
