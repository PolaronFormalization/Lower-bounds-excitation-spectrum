import Mathlib.Analysis.SpecialFunctions.PolarCoord
import StrongCoupling.Spatial.Fock.Adjoints
import StrongCoupling.Spatial.Occupation.OccupationActions

/-!
# Complex Gaussian Monomials
-/

section

/-! The maximal original annihilator on its partial occupation-number domain.
Closedness extends the exact occupation graph vectors, without a full-number
moment assumption on residual modes. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Topology Classical
namespace Spatial.Bosons
variable {J : Type*}

private theorem occupation_increment_injective (j : J) :
    Function.Injective (fun m : J →₀ ℕ => m+Finsupp.single j 1) := by
  intro m n h
  exact add_right_cancel h

private def partialOccupationAnnihilationCoordinates (b : HilbertBasis J ℂ OneBoson)
    (j : J) (u : BosonicFockSpace)
    (hu : Summable (fun m : J →₀ ℕ => (m j:ℝ) * ‖(occupationFockHilbertBasis b).repr u m‖^2)) :
    lp (fun _ : J →₀ ℕ => ℂ) 2 := by
  refine ⟨fun m => (Real.sqrt (m j+1:ℕ):ℂ) *
    (occupationFockHilbertBasis b).repr u (m+Finsupp.single j 1), ?_⟩
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
  have hs := hu.comp_injective (occupation_increment_injective j)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  convert hs using 1
  funext m
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Function.comp_def,Finsupp.add_apply,Finsupp.single_eq_same]

private def occupationAnnihilationBasisOutput (b : HilbertBasis J ℂ OneBoson)
    (j : J) (m : J →₀ ℕ) : BosonicFockSpace :=
  if m j=0 then 0 else (Real.sqrt (m j:ℝ):ℂ) • occupationFockVector b (m-Finsupp.single j 1)

private theorem partialOccupationAnnihilation_output_hasSum (b : HilbertBasis J ℂ OneBoson)
    (j : J) (u : BosonicFockSpace)
    (hu : Summable (fun m : J →₀ ℕ => (m j:ℝ) * ‖(occupationFockHilbertBasis b).repr u m‖^2)) :
    HasSum (fun m : J →₀ ℕ => (occupationFockHilbertBasis b).repr u m •
      occupationAnnihilationBasisOutput b j m)
      ((occupationFockHilbertBasis b).repr.symm (partialOccupationAnnihilationCoordinates b j u hu)) := by
  have hoff (m : J →₀ ℕ) (hm : m ∉ Set.range (fun n : J →₀ ℕ => n+Finsupp.single j 1)) :
      (occupationFockHilbertBasis b).repr u m • occupationAnnihilationBasisOutput b j m = 0 := by
    have hz : m j=0 := by
      by_contra hj
      exact hm ⟨m-Finsupp.single j 1,Finsupp.sub_add_single_one_cancel hj⟩
    simp [occupationAnnihilationBasisOutput,hz]
  apply ((occupation_increment_injective j).hasSum_iff hoff).mp
  have hs := (occupationFockHilbertBasis b).hasSum_repr
    ((occupationFockHilbertBasis b).repr.symm (partialOccupationAnnihilationCoordinates b j u hu))
  simp only [LinearIsometryEquiv.apply_symm_apply,occupationFockHilbertBasis_apply] at hs
  convert hs using 1
  funext m
  simp only [Function.comp_def,occupationAnnihilationBasisOutput,Finsupp.add_apply,
    Finsupp.single_eq_same,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,add_tsub_cancel_right]
  change (occupationFockHilbertBasis b).repr u (m+Finsupp.single j 1) •
      ((Real.sqrt (m j+1:ℕ):ℂ) • occupationFockVector b m) =
    ((Real.sqrt (m j+1:ℕ):ℂ) * (occupationFockHilbertBasis b).repr u (m+Finsupp.single j 1)) •
      occupationFockVector b m
  rw [smul_smul,mul_comm]

/-- Original maximal annihilator graph membership from the single-mode
occupation moment. No full-number-half hypothesis is imposed. -/
theorem occupation_partial_annihilation_graph (b : HilbertBasis J ℂ OneBoson)
    (j : J) (u : BosonicFockSpace)
    (hu : Summable (fun m : J →₀ ℕ => (m j:ℝ) * ‖(occupationFockHilbertBasis b).repr u m‖^2)) :
    (u,(occupationFockHilbertBasis b).repr.symm (partialOccupationAnnihilationCoordinates b j u hu)) ∈
      (ordinaryAnnihilation (b j)).graph := by
  have hi := (occupationFockHilbertBasis b).hasSum_repr u
  simp only [occupationFockHilbertBasis_apply] at hi
  have ho := partialOccupationAnnihilation_output_hasSum b j u hu
  have hp := hi.prodMk ho
  apply (ordinaryAnnihilation_closed (b j)).mem_of_tendsto hp
  apply Eventually.of_forall
  intro F
  exact (ordinaryAnnihilation (b j)).graph.sum_mem (fun m _ =>
    (ordinaryAnnihilation (b j)).graph.smul_mem ((occupationFockHilbertBasis b).repr u m)
      (occupationFock_annihilation_graph b m j))

theorem occupation_partial_annihilation_domain (b : HilbertBasis J ℂ OneBoson)
    (j : J) (u : BosonicFockSpace)
    (hu : Summable (fun m : J →₀ ℕ => (m j:ℝ) * ‖(occupationFockHilbertBasis b).repr u m‖^2)) :
    u ∈ (ordinaryAnnihilation (b j)).domain :=
  (ordinaryAnnihilation (b j)).mem_domain_of_mem_graph (occupation_partial_annihilation_graph b j u hu)

/-- A domain input for the unchanged maximal physical annihilator. -/
def occupationPartialAnnihilationInput (b : HilbertBasis J ℂ OneBoson)
    (j : J) (u : BosonicFockSpace)
    (hu : Summable (fun m : J →₀ ℕ => (m j:ℝ) * ‖(occupationFockHilbertBasis b).repr u m‖^2)) :
    (ordinaryAnnihilation (b j)).domain := ⟨u,occupation_partial_annihilation_domain b j u hu⟩

theorem occupation_partial_annihilation_coefficient (b : HilbertBasis J ℂ OneBoson)
    (j : J) (u : BosonicFockSpace)
    (hu : Summable (fun m : J →₀ ℕ => (m j:ℝ) * ‖(occupationFockHilbertBasis b).repr u m‖^2))
    (m : J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr
      (ordinaryAnnihilation (b j) (occupationPartialAnnihilationInput b j u hu)) m =
      (Real.sqrt (m j+1:ℕ):ℂ) *
        (occupationFockHilbertBasis b).repr u (m+Finsupp.single j 1) := by
  have he := (ordinaryAnnihilation (b j)).mem_graph_snd_inj
    ((ordinaryAnnihilation (b j)).mem_graph (occupationPartialAnnihilationInput b j u hu))
    (occupation_partial_annihilation_graph b j u hu) rfl
  rw [he,LinearIsometryEquiv.apply_symm_apply]
  rfl

end Spatial.Bosons

end
end

section

/-! Complex Gaussian moments for the manuscript coherent resolution.
Reuse mathlib's exact two-dimensional polar chart and Gamma substitution;
no higher-dimensional spherical integration infrastructure is introduced. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace Spatial.Analysis

private theorem factorial_exponential_integral (n : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t)*t^n ∂volume) = (n.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (s := (n : ℝ)+1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa only [add_sub_cancel_right,Real.rpow_natCast] using h.symm

private theorem gaussian_radial_moment (n : ℕ) :
    (∫ r : ℝ in Ioi 0, r*Real.exp (-(r^2))*r^(2*n) ∂volume) = (n.factorial : ℝ)/2 := by
  have h := integral_comp_rpow_Ioi_of_pos (g := fun t : ℝ => Real.exp (-t)*t^n)
    (p := 2) (by norm_num)
  have he : (∫ r : ℝ in Ioi 0, 2*(r*Real.exp (-(r^2))*r^(2*n)) ∂volume) =
      (∫ t : ℝ in Ioi 0, Real.exp (-t)*t^n ∂volume) := by
    calc
      _ = ∫ r : ℝ in Ioi 0, (2*r^(2-1 : ℝ)) • (Real.exp (-(r^(2:ℝ)))*(r^(2:ℝ))^n) ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r _
        simp only [Real.rpow_two,show (2-1 : ℝ) = 1 by norm_num,Real.rpow_one,smul_eq_mul]
        rw [← pow_mul]
        ring
      _ = _ := h
  rw [integral_const_mul,factorial_exponential_integral] at he
  linarith

/-- Exact unnormalized even radial moment on complex Lebesgue measure. -/
theorem integral_complex_gaussian_norm_pow (n : ℕ) :
    (∫ z : ℂ, Real.exp (-(‖z‖^2))*‖z‖^(2*n) ∂volume) = Real.pi*(n.factorial : ℝ) := by
  have h := Complex.integral_comp_polarCoord_symm
    (fun z : ℂ => Real.exp (-(‖z‖^2))*‖z‖^(2*n))
  calc
    _ = ∫ p : ℝ × ℝ in polarCoord.target,
        p.1 • (Real.exp (-(‖Complex.polarCoord.symm p‖^2))*‖Complex.polarCoord.symm p‖^(2*n)) ∂volume := h.symm
    _ = ∫ p : ℝ × ℝ in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1*Real.exp (-(p.1^2))*p.1^(2*n))*(1:ℝ) ∂volume := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      change p.1*(Real.exp (-(‖Complex.polarCoord.symm p‖^2))*‖Complex.polarCoord.symm p‖^(2*n)) =
        (p.1*Real.exp (-(p.1^2))*p.1^(2*n))*(1:ℝ)
      rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1]
      simp only [mul_one]
      ring
    _ = (∫ r : ℝ in Ioi 0, r*Real.exp (-(r^2))*r^(2*n) ∂volume)*
        (∫ _θ : ℝ in Ioo (-Real.pi) Real.pi, (1:ℝ) ∂volume) :=
      setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun r : ℝ => r*Real.exp (-(r^2))*r^(2*n)) (fun _θ : ℝ => (1:ℝ))
        (Ioi 0) (Ioo (-Real.pi) Real.pi)
    _ = Real.pi*(n.factorial : ℝ) := by
      rw [gaussian_radial_moment,setIntegral_const,
        Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      simp only [smul_eq_mul,mul_one]
      ring

/-- All even polynomial moments are genuinely integrable; their strictly
positive computed integrals rule out the Bochner nonintegrable-zero branch. -/
theorem integrable_complex_gaussian_norm_pow (n : ℕ) :
    Integrable (fun z : ℂ => Real.exp (-(‖z‖^2))*‖z‖^(2*n)) volume := by
  by_contra hn
  have hz := integral_undef hn
  rw [integral_complex_gaussian_norm_pow] at hz
  have hp : 0 < Real.pi*(n.factorial : ℝ) :=
    mul_pos Real.pi_pos (by exact_mod_cast Nat.factorial_pos n)
  exact (ne_of_gt hp) hz

/-- Gaussian-weighted mixed complex monomial in the source convention. -/
def complexGaussianMonomial (r s : ℕ) (z : ℂ) : ℂ :=
  (Real.exp (-(‖z‖^2)) : ℂ)*z^r*(starRingEnd ℂ z)^s

private theorem complexGaussianMonomial_norm (r s : ℕ) (z : ℂ) :
    ‖complexGaussianMonomial r s z‖ = Real.exp (-(‖z‖^2))*‖z‖^(r+s) := by
  simp only [complexGaussianMonomial,norm_mul,norm_pow,RCLike.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [pow_add]
  ring

/-- Absolute integrability precedes all monomial cancellation identities. -/
theorem complexGaussianMonomial_integrable (r s : ℕ) :
    Integrable (complexGaussianMonomial r s) volume := by
  let k := r+s
  have hi := (integrable_complex_gaussian_norm_pow 0).add (integrable_complex_gaussian_norm_pow k)
  apply hi.mono'
  · exact (show Continuous (complexGaussianMonomial r s) by
      unfold complexGaussianMonomial
      fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro z
    change ‖complexGaussianMonomial r s z‖ ≤
      Real.exp (-(‖z‖^2))*‖z‖^(2*0) + Real.exp (-(‖z‖^2))*‖z‖^(2*k)
    rw [complexGaussianMonomial_norm]
    have ht : ‖z‖^k ≤ 1+(‖z‖^k)^2 := by
      nlinarith [sq_nonneg (‖z‖^k-(1/2:ℝ))]
    calc
      _ ≤ Real.exp (-(‖z‖^2))*(1+(‖z‖^k)^2) := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      _ = _ := by
        rw [show 2*k = k*2 by omega,pow_mul]
        norm_num only [Nat.mul_zero,pow_zero]
        ring

private theorem complex_angular_character_integral (r s : ℕ) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi,
      Complex.exp ((((r:ℂ)-(s:ℂ))*Complex.I)*(θ:ℂ)) ∂volume) =
      if r=s then ((2*Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hrs : r=s
  · subst s
    simp only [sub_self,zero_mul,Complex.exp_zero]
    rw [setIntegral_const,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    simp only [sub_neg_eq_add,Complex.real_smul,mul_one]
    push_cast
    ring
  · rw [ite_eq_right hrs]
    let c : ℂ := ((r:ℂ)-(s:ℂ))*Complex.I
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hrs)) Complex.I_ne_zero
    have he : Complex.exp (c*(Real.pi:ℂ)) = Complex.exp (c*((-Real.pi:ℝ):ℂ)) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨(r:ℤ)-(s:ℤ),?_⟩
      dsimp [c]
      push_cast
      ring
    have hi := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    rw [he,sub_self,zero_div] at hi
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact hi

private theorem complex_polar_monomial (r s : ℕ) (p : ℝ × ℝ) :
    (Complex.polarCoord.symm p)^r*(starRingEnd ℂ (Complex.polarCoord.symm p))^s =
      (p.1:ℂ)^(r+s)*Complex.exp ((((r:ℂ)-(s:ℂ))*Complex.I)*(p.2:ℂ)) := by
  have hc : starRingEnd ℂ (Complex.exp ((p.2:ℂ)*Complex.I)) =
      Complex.exp (-((p.2:ℂ)*Complex.I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [Complex.polarCoord_symm_apply,← Complex.exp_ofReal_mul_I]
  calc
    _ = (p.1:ℂ)^(r+s)*
        ((Complex.exp ((p.2:ℂ)*Complex.I))^r*(Complex.exp (-((p.2:ℂ)*Complex.I)))^s) := by
      rw [map_mul,Complex.conj_ofReal,hc]
      simp only [mul_pow,pow_add]
      ring
    _ = _ := by
      rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
      congr 2
      ring

private theorem complexGaussianMonomial_self (n : ℕ) (z : ℂ) :
    complexGaussianMonomial n n z = ((Real.exp (-(‖z‖^2))*‖z‖^(2*n) : ℝ) : ℂ) := by
  have hp : z^n*(starRingEnd ℂ z)^n = ((‖z‖^(2*n):ℝ):ℂ) := by
    rw [← mul_pow,Complex.mul_conj']
    simp only [← Complex.ofReal_pow,← pow_mul]
  rw [complexGaussianMonomial,mul_assoc,hp,Complex.ofReal_mul]

/-- Exact complex Gaussian monomial integral, including the off-diagonal
cancellation and the pi normalization of complex volume. -/
theorem integral_complexGaussianMonomial (r s : ℕ) :
    (∫ z : ℂ, complexGaussianMonomial r s z ∂volume) =
      if r=s then (Real.pi:ℂ)*(r.factorial:ℂ) else 0 := by
  by_cases hrs : r=s
  · subst s
    rw [ite_eq_left rfl]
    have he : complexGaussianMonomial r r =
        fun z : ℂ => ((Real.exp (-(‖z‖^2))*‖z‖^(2*r):ℝ):ℂ) :=
      funext (complexGaussianMonomial_self r)
    rw [he]
    have hi : (∫ z : ℂ, (Complex.ofReal
        (Real.exp (-(‖z‖^2))*‖z‖^(2*r))) ∂volume) =
        Complex.ofReal (∫ z : ℂ, Real.exp (-(‖z‖^2))*‖z‖^(2*r) ∂volume) :=
      integral_ofReal
    calc
      _ = Complex.ofReal (∫ z : ℂ, Real.exp (-(‖z‖^2))*‖z‖^(2*r) ∂volume) := hi
      _ = Complex.ofReal (Real.pi*(r.factorial:ℝ)) :=
        congrArg Complex.ofReal (integral_complex_gaussian_norm_pow r)
      _ = _ := by simp only [Complex.ofReal_mul,Complex.ofReal_natCast]
  · rw [ite_eq_right hrs]
    have h := Complex.integral_comp_polarCoord_symm (complexGaussianMonomial r s)
    calc
      _ = ∫ p : ℝ × ℝ in polarCoord.target,
          p.1 • complexGaussianMonomial r s (Complex.polarCoord.symm p) ∂volume := h.symm
      _ = ∫ p : ℝ × ℝ in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ((p.1*Real.exp (-(p.1^2))*p.1^(r+s):ℝ):ℂ)*
            Complex.exp ((((r:ℂ)-(s:ℂ))*Complex.I)*(p.2:ℂ)) ∂volume := by
        apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro p hp
        change p.1 • ((Real.exp (-(‖Complex.polarCoord.symm p‖^2)):ℂ)*
          (Complex.polarCoord.symm p)^r*(starRingEnd ℂ (Complex.polarCoord.symm p))^s) = _
        rw [Complex.real_smul,Complex.norm_polarCoord_symm,abs_of_pos hp.1]
        rw [mul_assoc (Real.exp (-(p.1^2)):ℂ),complex_polar_monomial]
        push_cast
        ring
      _ = (∫ ρ : ℝ in Ioi 0, ((ρ*Real.exp (-(ρ^2))*ρ^(r+s):ℝ):ℂ) ∂volume)*
          (∫ θ : ℝ in Ioo (-Real.pi) Real.pi,
            Complex.exp ((((r:ℂ)-(s:ℂ))*Complex.I)*(θ:ℂ)) ∂volume) :=
        setIntegral_prod_mul (L := ℂ) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun ρ : ℝ => ((ρ*Real.exp (-(ρ^2))*ρ^(r+s):ℝ):ℂ))
          (fun θ : ℝ => Complex.exp ((((r:ℂ)-(s:ℂ))*Complex.I)*(θ:ℂ)))
          (Ioi 0) (Ioo (-Real.pi) Real.pi)
      _ = 0 := by rw [complex_angular_character_integral r s,ite_eq_right hrs,mul_zero]

/-- The source's pi-inverse normalized identity. -/
theorem normalized_integral_complexGaussianMonomial (r s : ℕ) :
    (Real.pi:ℂ)⁻¹*(∫ z : ℂ, complexGaussianMonomial r s z ∂volume) =
      if r=s then (r.factorial:ℂ) else 0 := by
  rw [integral_complexGaussianMonomial]
  by_cases h : r=s
  · rw [ite_eq_left h,ite_eq_left h,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),one_mul]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

end Spatial.Analysis

end
end
