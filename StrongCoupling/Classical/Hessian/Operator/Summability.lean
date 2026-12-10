module

public import StrongCoupling.Analysis.Spectral.KernelColumns
public import StrongCoupling.Classical.Electron.Response
public import StrongCoupling.Classical.Hessian.Operator.IntegralOperator

/-!
# Square summability of the response on orthonormal families
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Spectral

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

private lemma norm_hessianSpatialFactor_eq_kernel (ψ : E → ℂ)
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (h3 : MemLp ψ 3 (volume : Measure E)) (f : L²₃) :
    ‖hessianSpatialFactor ψ h3 f‖ =
      ‖hessianMomentumKernelOperator (h2.toLp ψ) ((physicalFourier ℝ³ ℂ) f)‖ := by
  rw [← physicalFourier_hessianSpatialFactor_eq_kernel ψ h1 h2 h3 f]
  exact (((physicalFourier ℝ³ ℂ)).norm_map _).symm

/-- The spatial factor has the exact finite-column bound of its L² kernel. -/
theorem hessianSpatialFactor_finiteFamily_bound (ψ : E → ℂ)
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (h3 : MemLp ψ 3 (volume : Measure E)) {n : ℕ}
    (f : Fin n → L²₃) (hf : Orthonormal ℂ f) :
    (∑ j, ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2) ≤
      ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  simp_rw [norm_hessianSpatialFactor_eq_kernel ψ h1 h2 h3]
  exact sum_norm_kernelOperator_sq_le _ _
    (hf.comp_linearIsometryEquiv ((physicalFourier ℝ³ ℂ)))

/-- Squared norms of the smoothed columns are summable on every orthonormal sequence. -/
theorem hessianSpatialFactor_column_summable (ψ : E → ℂ)
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (h3 : MemLp ψ 3 (volume : Measure E))
    (f : ℕ → L²₃) (hf : Orthonormal ℂ f) :
    Summable (fun j => ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2) := by
  simp_rw [norm_hessianSpatialFactor_eq_kernel ψ h1 h2 h3]
  exact summable_norm_kernelOperator_sq _ _
    (hf.comp_linearIsometryEquiv ((physicalFourier ℝ³ ℂ)))

/-- The concrete kernel norm controls the full spatial column sum. -/
theorem hessianSpatialFactor_column_tsum_le (ψ : E → ℂ)
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (h3 : MemLp ψ 3 (volume : Measure E))
    (f : ℕ → L²₃) (hf : Orthonormal ℂ f) :
    (∑' j, ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2) ≤
      ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  simp_rw [norm_hessianSpatialFactor_eq_kernel ψ h1 h2 h3]
  exact tsum_norm_kernelOperator_sq_le _ _
    (hf.comp_linearIsometryEquiv ((physicalFourier ℝ³ ℂ)))

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

/-- The response RQ(-2ψ I₁η), with values in the H¹ graph. -/
def hessianElectronResponse (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E)) :
    L²₃ →L[ℂ] WeakSpace 1 :=
  (reducedInverseH1 u hmass henergy r hr hpos hu).comp
    ((-2 : ℂ) • hessianRieszProduct ψ h3)

lemma hessianElectronResponse_mem (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (η : L²₃) :
    hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η ∈
      electronOrthogonal u :=
  reducedInverseH1_mem u hmass henergy r hr hpos hu _

/-- The variational identity bounds the energy of the response by the forcing pairing. -/
lemma hessianElectronResponse_energy_le (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (η : L²₃) :
    electronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) ≤
      2 * ‖hessianSpatialFactor ψ h3 η‖ *
        ‖hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η‖ := by
  let t := hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η
  have ht : t ∈ electronOrthogonal u :=
    hessianElectronResponse_mem u hmass henergy r hr hpos hu ψ h3 η
  have he := reducedInverseH1_spec u hmass henergy r hr hpos hu
    ((-2 : ℂ) • hessianRieszProduct ψ h3 η) t ht
  change electronSesq u hmass henergy t t =
    ⟪t.val (MultiIndex.zero 1), (-2 : ℂ) • hessianRieszProduct ψ h3 η⟫_ℂ at he
  rw [electronSesq_self] at he
  have hn := congrArg norm he
  rw [Complex.norm_real, Real.norm_of_nonneg (electronForm_nonneg u hmass henergy t),
    inner_smul_right, norm_mul] at hn
  have htwo : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [htwo, norm_inner_symm] at hn
  have hb := norm_hessianRieszProduct_inner_le ψ h3 η t
  change electronForm u t ≤ _
  rw [hn]
  nlinarith

/-- Coercivity bounds the response energy by the squared norm of the spatial factor. -/
theorem hessianElectronResponse_energy_domination (ψ : E → ℂ)
    (h3 : MemLp ψ 3 (volume : Measure E)) (c : ℝ) (hc : 0 < c)
    (hco : ∀ h : WeakSpace 1, h ∈ electronOrthogonal u →
      c * ‖h‖ ^ 2 ≤ electronForm u h) (η : L²₃) :
    electronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) ≤
      (4 / c) * ‖hessianSpatialFactor ψ h3 η‖ ^ 2 := by
  let t := hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η
  let a := electronForm u t
  let b := ‖hessianSpatialFactor ψ h3 η‖
  have ha : 0 ≤ a := electronForm_nonneg u hmass henergy t
  have hb : 0 ≤ b := norm_nonneg _
  have he : a ≤ 2 * b * ‖t‖ :=
    hessianElectronResponse_energy_le u hmass henergy r hr hpos hu ψ h3 η
  have ht := hco t (hessianElectronResponse_mem u hmass henergy r hr hpos hu ψ h3 η)
  have hs : a ^ 2 ≤ (2 * b * ‖t‖) ^ 2 :=
    (sq_le_sq₀ ha (by positivity)).2 he
  have hs' := mul_le_mul_of_nonneg_left hs hc.le
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * b ^ 2)
  have hca : c * a ≤ 4 * b ^ 2 := by
    by_cases hz : a = 0
    · rw [hz, mul_zero]; positivity
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      by_contra h
      have hp : 0 < a * (c * a - 4 * b ^ 2) :=
        mul_pos hap (by linarith)
      nlinarith [hs', ht']
  change a ≤ (4 / c) * b ^ 2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).2 (by nlinarith [hca])

/-- Such a constant exists by the verified electron ground-state gap. -/
theorem exists_hessianElectronResponse_energy_domination :
    ∃ c : ℝ, 0 < c ∧ ∀ (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))
      (η : L²₃),
      electronForm u (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 η) ≤
        (4 / c) * ‖hessianSpatialFactor ψ h3 η‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, hh⟩ :=
    exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  refine ⟨c, hc, ?_⟩
  intro ψ h3 η
  exact hessianElectronResponse_energy_domination u hmass henergy r hr hpos hu ψ h3 c hc
    (fun h hhmem => (hh h ((mem_electronOrthogonal u h).mp hhmem)).1) η

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h1 : Integrable ψ (volume : Measure E))
    (h2 : MemLp ψ 2 (volume : Measure E)) (h3 : MemLp ψ 3 (volume : Measure E))
    (c : ℝ) (hc : 0 < c)
    (hco : ∀ h : WeakSpace 1, h ∈ electronOrthogonal u →
      c * ‖h‖ ^ 2 ≤ electronForm u h)

include h1 h2 c hc hco

/-- The finite-family response energy is controlled by the kernel. -/
theorem hessianElectronResponse_finiteFamily_bound {n : ℕ}
    (f : Fin n → L²₃) (hf : Orthonormal ℂ f) :
    (∑ j, electronForm u
      (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j))) ≤
        (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  calc
    _ ≤ ∑ j, (4 / c) * ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2 :=
      Finset.sum_le_sum (fun j _ => hessianElectronResponse_energy_domination
        u hmass henergy r hr hpos hu ψ h3 c hc hco (f j))
    _ = (4 / c) * ∑ j, ‖hessianSpatialFactor ψ h3 (f j)‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hessianSpatialFactor_finiteFamily_bound ψ h1 h2 h3 f hf) (by positivity)

/-- Summability of the response energies follows by domination by the spatial columns. -/
theorem hessianElectronResponse_energy_column_summable
    (f : ℕ → L²₃) (hf : Orthonormal ℂ f) :
    Summable (fun j => electronForm u
      (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j))) := by
  exact Summable.of_nonneg_of_le
    (fun j => electronForm_nonneg u hmass henergy _)
    (fun j => hessianElectronResponse_energy_domination
      u hmass henergy r hr hpos hu ψ h3 c hc hco (f j))
    ((hessianSpatialFactor_column_summable ψ h1 h2 h3 f hf).mul_left (4 / c))

/-- The column sum is finite and has a concrete kernel-norm bound. -/
theorem hessianElectronResponse_energy_column_tsum_le
    (f : ℕ → L²₃) (hf : Orthonormal ℂ f) :
    (∑' j, electronForm u
      (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j))) ≤
        (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  apply Real.tsum_le_of_sum_range_le
    (fun j => electronForm_nonneg u hmass henergy _)
  intro n
  have hb := hessianElectronResponse_finiteFamily_bound u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc hco (fun j : Fin n => f j)
      (hf.comp Fin.val Fin.val_injective)
  exact (Fin.sum_univ_eq_sum_range
    (fun j : ℕ => electronForm u
      (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j))) n) ▸ hb

/-- Coercivity also makes the H¹ squared columns summable. -/
theorem hessianElectronResponse_h1_column_summable
    (f : ℕ → L²₃) (hf : Orthonormal ℂ f) :
    Summable (fun j =>
      ‖hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (f j)‖ ^ 2) := by
  have he := hessianElectronResponse_energy_column_summable
    u hmass henergy r hr hpos hu ψ h1 h2 h3 c hc hco f hf
  apply Summable.of_nonneg_of_le (fun j => sq_nonneg _) _ (he.mul_left c⁻¹)
  intro j
  have ht := hco _ (hessianElectronResponse_mem u hmass henergy r hr hpos hu ψ h3 (f j))
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).2 (by nlinarith [ht])

end StrongCoupling.Pekar

end
