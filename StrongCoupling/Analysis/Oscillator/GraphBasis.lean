module

public import StrongCoupling.Analysis.Oscillator.Graph

/-!
# Hermite coordinates in the oscillator graph norm
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
noncomputable section

namespace StrongCoupling.Oscillator
open SchwartzMap

theorem schwartzPosition_eq_ladders (f : SchwartzMap ℝ ℝ) :
    schwartzPosition f = (Real.sqrt 2)⁻¹ •
      (schwartzLowering f + schwartzRaising f) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  ext x
  simp only [schwartzPosition_apply, smul_apply, add_apply,
    schwartzLowering_apply, schwartzRaising_apply, smul_eq_mul]
  field_simp
  rw [hs]
  ring

theorem schwartzDerivative_eq_ladders (f : SchwartzMap ℝ ℝ) :
    derivCLM ℝ ℝ f = (Real.sqrt 2)⁻¹ •
      (schwartzLowering f - schwartzRaising f) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  ext x
  simp only [derivCLM_apply, smul_apply, sub_apply,
    schwartzLowering_apply, schwartzRaising_apply, smul_eq_mul]
  field_simp
  rw [hs]
  ring

/-- Classical differentiation commutes with the real-to-complex embedding. -/
theorem derivCLM_postcomp_ofReal (f : SchwartzMap ℝ ℝ) :
    derivCLM ℂ ℂ (postcompCLM Complex.ofRealCLM f) =
      postcompCLM Complex.ofRealCLM (derivCLM ℝ ℝ f) := by
  ext x
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)
  change HasDerivAt (postcompCLM Complex.ofRealCLM f : ℝ → ℂ)
    ((deriv f x : ℝ) : ℂ) x at hd
  simpa only [derivCLM_apply, postcompCLM_apply, Complex.ofRealCLM_apply] using hd.deriv

/-- Multiplication by x commutes with the same embedding. -/
theorem position_postcomp_ofReal (f : SchwartzMap ℝ ℝ) :
    positionSchwartz (postcompCLM Complex.ofRealCLM f) =
      postcompCLM Complex.ofRealCLM (schwartzPosition f) := by
  ext x
  simp only [positionSchwartz_apply, postcompCLM_apply,
    Complex.ofRealCLM_apply, schwartzPosition_apply, Complex.ofReal_mul]

/-- The number eigenvalue equation implies the differential oscillator equation. -/
theorem hermiteFunction_eigenvalue (n : ℕ) :
    schwartzPosition (schwartzPosition (hermiteFunction n)) -
      derivCLM ℝ ℝ (derivCLM ℝ ℝ (hermiteFunction n)) =
      (2 * n + 1 : ℝ) • hermiteFunction n := by
  have he := schwartzNumber_hermiteFunction n
  unfold schwartzRaising schwartzLowering at he
  simp only [smul_apply, add_apply, sub_apply, map_smul, map_add,
    derivCLM_schwartzPosition] at he
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  ext x
  have hx := congrArg (fun f : SchwartzMap ℝ ℝ => f x) he
  simp only [smul_apply, smul_eq_mul, add_apply, sub_apply] at hx ⊢
  field_simp at hx
  rw [hs] at hx
  nlinarith

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator

/-- Symmetry of multiplication by position gives the test pairing. -/
theorem position_test_pairing {f h : State} (hp : (f, h) ∈ position.graph)
    (φ : SchwartzMap ℝ ℂ) :
    inner ℂ (φ.toLp 2 volume) h = inner ℂ ((positionSchwartz φ).toLp 2 volume) f := by
  obtain ⟨u, hu, hv⟩ := position.mem_graph_iff.mp hp
  obtain ⟨v, hv₀, hv₁⟩ := position.mem_graph_iff.mp (position_schwartz_graph φ)
  have hs := MathPhys.L2.realMultiplier_symmetric (H := ℂ) (μ := (volume : Measure ℝ))
    (fun x : ℝ => x) v u
  rw [hv₁, hu, hv₀, hv] at hs
  exact hs.symm

/-- Embed a Schwartz function into the oscillator graph. -/
def schwartzGraph (φ : SchwartzMap ℝ ℂ) : graph :=
  ⟨WithLp.toLp 2 ![φ.toLp 2 volume,
      (SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume,
      (positionSchwartz φ).toLp 2 volume],
    ⟨hasWeakDerivative_schwartz φ, position_schwartz_graph φ⟩⟩

@[simp] theorem schwartzGraph_state (φ : SchwartzMap ℝ ℂ) :
    (schwartzGraph φ).val 0 = φ.toLp 2 volume := rfl

@[simp] theorem schwartzGraph_derivative (φ : SchwartzMap ℝ ℂ) :
    (schwartzGraph φ).val 1 = (SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume := rfl

@[simp] theorem schwartzGraph_position (φ : SchwartzMap ℝ ℂ) :
    (schwartzGraph φ).val 2 = (positionSchwartz φ).toLp 2 volume := rfl

/-- Integration by parts against a Schwartz graph vector. -/
theorem graph_pairing_schwartz (φ : SchwartzMap ℝ ℂ) (u : graph) :
    inner ℂ (schwartzGraph φ) u =
      inner ℂ (φ.toLp 2 volume) (u.val 0) +
      inner ℂ ((positionSchwartz (positionSchwartz φ)).toLp 2 volume) (u.val 0) -
      inner ℂ ((SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ φ)).toLp 2 volume)
        (u.val 0) := by
  have hw := (mem_graph u.val).mp u.property |>.1
  have hp := (mem_graph u.val).mp u.property |>.2
  change inner ℂ (schwartzGraph φ).val u.val = _
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_succ, Fin.isValue, schwartzGraph_state,
    schwartzGraph_derivative, schwartzGraph_position, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [hw.test_schwartz (SchwartzMap.derivCLM ℂ ℂ φ),
    position_test_pairing hp (positionSchwartz φ)]
  ring

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open SchwartzMap

/-- The differential oscillator equation on complex Schwartz space. -/
theorem complexHermiteFunction_eigenvalue (n : ℕ) :
    positionSchwartz (positionSchwartz (complexHermiteFunction n)) -
      derivCLM ℂ ℂ (derivCLM ℂ ℂ (complexHermiteFunction n)) =
      (2 * n + 1 : ℝ) • complexHermiteFunction n := by
  change positionSchwartz
      (positionSchwartz (postcompCLM Complex.ofRealCLM (hermiteFunction n))) -
    derivCLM ℂ ℂ (derivCLM ℂ ℂ (postcompCLM Complex.ofRealCLM (hermiteFunction n))) = _
  rw [position_postcomp_ofReal, position_postcomp_ofReal,
    derivCLM_postcomp_ofReal, derivCLM_postcomp_ofReal, ← map_sub,
    hermiteFunction_eigenvalue, map_smul]
  rfl

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator

/-- Pairing against the Hermite graph vector gives the weight 2n + 2. -/
theorem graph_pairing_hermite (n : ℕ) (u : graph) :
    inner ℂ (schwartzGraph (complexHermiteFunction n)) u =
      ((2 * n + 2 : ℝ) : ℂ) * inner ℂ (hermiteL2 n) (u.val 0) := by
  let φ := complexHermiteFunction n
  let T := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)
  have he := congrArg T (complexHermiteFunction_eigenvalue n)
  simp only [map_sub, map_smul] at he
  have hi :
      inner ℂ ((positionSchwartz (positionSchwartz φ)).toLp 2 volume) (u.val 0) -
        inner ℂ ((SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ φ)).toLp 2 volume)
          (u.val 0) =
      inner ℂ ((2 * n + 1 : ℝ) • φ.toLp 2 volume) (u.val 0) := by
    rw [← inner_sub_left]
    exact congrArg (fun v : State => inner ℂ v (u.val 0)) he
  rw [graph_pairing_schwartz]
  have hscalar : inner ℂ ((2 * n + 1 : ℝ) • φ.toLp 2 volume) (u.val 0) =
      ((2 * n + 1 : ℝ) : ℂ) * inner ℂ (φ.toLp 2 volume) (u.val 0) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal]
    rfl
  change inner ℂ (φ.toLp 2 volume) (u.val 0) + _ - _ =
    ((2 * n + 2 : ℝ) : ℂ) * inner ℂ (φ.toLp 2 volume) (u.val 0)
  rw [show ∀ a b c : ℂ, a + b - c = a + (b - c) by intros; ring, hi, hscalar]
  push_cast
  ring

/-- The state component determines the derivative and position components uniquely. -/
theorem graph_state_injective : Function.Injective (fun u : graph => u.val 0) := by
  intro u v huv
  change u.val 0 = v.val 0 at huv
  have hu := (mem_graph u.val).mp u.property
  have hv := (mem_graph v.val).mp v.property
  have hd : u.val 1 = v.val 1 := by
    apply HasWeakDerivative.unique hu.1
    rw [huv]
    exact hv.1
  have hp : u.val 2 = v.val 2 := position.mem_graph_snd_inj hu.2 hv.2 huv
  apply Subtype.ext
  apply (WithLp.linearEquiv 2 ℂ (Fin 3 → State)).injective
  funext i
  fin_cases i
  · exact huv
  · exact hd
  · exact hp

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator

/-- Scalar multiplication in the first argument of the graph inner product. -/
theorem graph_inner_smul_left (z : ℂ) (u v : graph) :
    inner ℂ (z • u) v = (starRingEnd ℂ) z * inner ℂ u v := by
  change inner ℂ (z • u.val) v.val = (starRingEnd ℂ) z * inner ℂ u.val v.val
  exact inner_smul_left _ _ _

theorem graph_inner_smul_right (z : ℂ) (u v : graph) :
    inner ℂ u (z • v) = z * inner ℂ u v := by
  change inner ℂ u.val (z • v.val) = z * inner ℂ u.val v.val
  exact inner_smul_right _ _ _

/-- Normalized Hermite vectors for the complete oscillator graph norm. -/
def hermiteGraphVector (n : ℕ) : graph :=
  (((Real.sqrt (2 * n + 2 : ℝ))⁻¹ : ℝ) : ℂ) •
    schwartzGraph (complexHermiteFunction n)

theorem orthonormal_hermiteGraphVector : Orthonormal ℂ hermiteGraphVector := by
  rw [orthonormal_iff_ite]
  intro n m
  simp only [hermiteGraphVector, graph_inner_smul_left, graph_inner_smul_right,
    Complex.conj_ofReal, graph_pairing_hermite, schwartzGraph_state]
  change _ * (_ * (((2 * n + 2 : ℝ) : ℂ) *
    inner ℂ (hermiteL2 n) (hermiteL2 m))) = _
  rw [orthonormal_iff_ite.mp orthonormal_hermiteL2 n m]
  by_cases h : n = m
  · subst m
    simp only [ite_true, mul_one]
    have hs : Real.sqrt (2 * n + 2 : ℝ) ^ 2 = 2 * n + 2 := Real.sq_sqrt (by positivity)
    have hn : Real.sqrt (2 * n + 2 : ℝ) ≠ 0 := by positivity
    norm_cast
    push_cast
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)]
  · simp [h]

/-- Orthogonality to all graph Hermite vectors implies orthogonality of the state to every Hermite
function. Uniqueness of the remaining components then gives the zero graph vector. -/
theorem eq_zero_of_inner_hermiteGraphVector (u : graph)
    (h : ∀ n, inner ℂ (hermiteGraphVector n) u = 0) : u = 0 := by
  apply graph_state_injective
  change u.val 0 = 0
  apply eq_zero_of_inner_hermiteL2
  intro n
  have hn : ((((Real.sqrt (2 * n + 2 : ℝ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (inv_ne_zero (show Real.sqrt (2 * n + 2 : ℝ) ≠ 0 by positivity))
  have hw : (((2 * n + 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * n + 2 : ℝ) ≠ 0 by positivity)
  have he := h n
  simp only [hermiteGraphVector, graph_inner_smul_left, Complex.conj_ofReal,
    graph_pairing_hermite] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)).resolve_left hw

/-- The normalized Hermite graph vectors form a Hilbert basis for the graph norm. -/
def hermiteGraphHilbertBasis : HilbertBasis ℕ ℂ graph :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteGraphVector (by
    apply bot_unique
    intro u hu
    change u = 0
    apply eq_zero_of_inner_hermiteGraphVector
    intro n
    exact (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨n, rfl⟩))

@[simp] theorem hermiteGraphHilbertBasis_apply (n : ℕ) :
    hermiteGraphHilbertBasis n = hermiteGraphVector n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

end StrongCoupling.Oscillator
