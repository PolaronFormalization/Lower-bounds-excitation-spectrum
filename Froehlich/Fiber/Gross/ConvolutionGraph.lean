module

public import Froehlich.Fiber.Gross.ConvolutionSector
public import Froehlich.Fiber.Kinetic
public import MathPhys.QFT.Fock.Field

/-!
# Annihilation on complete free graph coordinates

The actual annihilation operator composed with `(H₀(P)+1)⁻¹` is bounded
by half the square root of the convolution bound. The input is explicitly
in the number-root domain and hence in the original maximal annihilation
domain. Coefficient subtraction is preserved, so convolution tail bounds
give operator-norm Cauchy estimates on a fixed complete carrier.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Fiber.Gross

/-- Graph coordinates viewed in the actual square-root number domain. -/
def graphNumberInput (P : Fock.Momentum) : Fock.Space →ₗ[ℂ] Fock.NumberRoot :=
  (numberInput P).comp (graphEnergyInput P)

@[simp] theorem graphNumberInput_coe (P : Fock.Momentum) (u : Fock.Space) :
    (graphNumberInput P u : Fock.Space) = graphEmbedding P u :=
  (freeEnergyForm P).toCoerciveForm.formCoordinate_embedding (graphInput P u)

/-- The literal annihilation action on normalized complete graph coordinates. -/
def annihilationGraphLinear (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    Fock.Space →ₗ[ℂ] Fock.Space := (Fock.annihilationOnRoot f).comp (graphNumberInput P)

theorem annihilationGraphLinear_apply (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    (u : Fock.Space) (n : ℕ) :
    annihilationGraphLinear P f u n =
      Fock.annihilationSector f n (sectorGraphEmbedding P (n + 1) (u (n + 1))) := by
  change Fock.annihilationSector f n ((graphNumberInput P u : Fock.Space) (n + 1)) = _
  rw [graphNumberInput_coe, graphEmbedding_apply]

/-- The exact Frank–Schlein bound on complete shifted graph coordinates. -/
theorem annihilationGraphLinear_bound (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    {C : ℝ} (hC : 0 ≤ C) (hconv : ∀ q, Fock.convolutionIntegral f q ≤ C) (u : Fock.Space) :
    ‖annihilationGraphLinear P f u‖ ≤ ((1 / 2 : ℝ) * Real.sqrt C) * ‖u‖ := by
  let b := (1 / 2 : ℝ) * Real.sqrt C
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsector (n : ℕ) : ‖annihilationGraphLinear P f u n‖ ^ 2 ≤ b ^ 2 * ‖u (n + 1)‖ ^ 2 := by
    rw [annihilationGraphLinear_apply, ← mul_pow]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mpr
    exact ((Fock.annihilationSector f n).comp (sectorGraphEmbedding P (n + 1))).le_of_opNorm_le
      (annihilationSector_graph_norm_le P f hC hconv n) _
  have hv := (lp.memℓp_two_iff_sq _).mp (lp.memℓp (annihilationGraphLinear P f u))
  have hu := (lp.memℓp_two_iff_sq _).mp (lp.memℓp u)
  have hu' : Summable (fun n => ‖u (n + 1)‖ ^ 2) := (summable_nat_add_iff 1).mpr hu
  have hsum := Summable.tsum_le_tsum hsector hv (hu'.mul_left (b ^ 2))
  rw [tsum_mul_left] at hsum
  have hu0 : (∑' n, ‖u (n + 1)‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [Fock.norm_sq_eq_tsum, hu.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [mul_pow, Fock.norm_sq_eq_tsum]
  exact hsum.trans (mul_le_mul_of_nonneg_left hu0 (sq_nonneg b))

/-- Annihilation composed with the actual free shifted resolvent. -/
def annihilationGraph (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    Fock.Space →L[ℂ] Fock.Space :=
  (annihilationGraphLinear P f).mkContinuous ((1 / 2 : ℝ) * ‖f‖) (fun u => by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using
      annihilationGraphLinear_bound P f (sq_nonneg ‖f‖) (Fock.convolutionIntegral_le f) u)

@[simp] theorem annihilationGraph_apply (P : Fock.Momentum) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    annihilationGraph P f u = Fock.annihilationOnRoot f (graphNumberInput P u) := rfl

theorem annihilationGraph_norm_le (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    {C : ℝ} (hC : 0 ≤ C) (hconv : ∀ q, Fock.convolutionIntegral f q ≤ C) :
    ‖annihilationGraph P f‖ ≤ (1 / 2 : ℝ) * Real.sqrt C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (annihilationGraphLinear_bound P f hC hconv)

/-- The graph-coordinate construction retains the actual maximal annihilation graph. -/
theorem annihilationGraph_graph (P : Fock.Momentum) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    (graphEmbedding P u, annihilationGraph P f u) ∈ (Fock.annihilation f).graph := by
  have h := (Fock.annihilation f).mem_graph
    ⟨(graphNumberInput P u : Fock.Space), Fock.annihilation_mem_root f (graphNumberInput P u)⟩
  change ((graphNumberInput P u : Fock.Space), annihilationGraph P f u) ∈ _ at h
  simpa only [graphNumberInput_coe] using h

theorem annihilationGraph_sub (P : Fock.Momentum) (f g : Fock.OneParticleSpace) :
    annihilationGraph P (f - g) = annihilationGraph P f - annihilationGraph P g := by
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fun L : Fock.NumberRoot →ₗ[ℂ] Fock.Space => L (graphNumberInput P u))
    (Fock.annihilationOnRoot_sub f g)

@[simp] theorem annihilationGraph_zero (P : Fock.Momentum) : annihilationGraph P 0 = 0 := by
  have h := annihilationGraph_sub P (0 : Fock.OneParticleSpace) 0
  simpa only [sub_self] using h

/-- The bounded graph map agrees with ordinary annihilation on every free-domain vector. -/
theorem annihilationGraph_on_free (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    (u : (freeHamiltonian P).domain) :
    annihilationGraph P f (graphCoordinates P u) =
      Fock.annihilationOnRoot f (numberInput P ((freeEnergyForm P).toCoerciveForm.formCoordinate u)) := by
  change Fock.annihilationOnRoot f
    (numberInput P ((freeEnergyForm P).toCoerciveForm.formCoordinate
      (graphInput P (graphCoordinates P u)))) = _
  rw [graphInput_coordinates]

/-- The Frank–Schlein estimate on the actual full free operator domain. -/
theorem annihilation_free_bound (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    {C : ℝ} (hC : 0 ≤ C) (hconv : ∀ q, Fock.convolutionIntegral f q ≤ C)
    (u : (freeHamiltonian P).domain) :
    ‖Fock.annihilationOnRoot f (numberInput P ((freeEnergyForm P).toCoerciveForm.formCoordinate u))‖ ≤
      ((1 / 2 : ℝ) * Real.sqrt C) * ‖freeHamiltonian P u + (u : Fock.Space)‖ := by
  rw [← annihilationGraph_on_free]
  exact (annihilationGraph P f).le_of_opNorm_le (annihilationGraph_norm_le P f hC hconv) _

end Froehlich.Fiber.Gross
