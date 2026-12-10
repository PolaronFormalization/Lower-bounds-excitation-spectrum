module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.CoulombRegularity
public import StrongCoupling.Analysis.Sobolev.EllipticRegularity
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Analysis.Sobolev.Representatives
public import StrongCoupling.Classical.Hessian.Radial.Linearization
public import StrongCoupling.Classical.Regularity.Potential
public import StrongCoupling.Analysis.Sobolev.Products

/-!
# Bootstrapping a weak solution to all Sobolev orders
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

private lemma coulomb_product_order {m : ℕ} (ρ : WeakSpace m)
    (d : ℝ³ → ℂ)
    (hd : ρ.val (MultiIndex.zero m) =ᵐ[volume] d)
    (hd₁ : MemLp d 1 volume) (hd₃ : MemLp d 3 volume)
    (v : WeakSpace m) :
    ∃ w : WeakSpace m, w.val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => coulombPotential d x * v.val (MultiIndex.zero m) x) := by
  have h₁ : Integrable (ρ.val (MultiIndex.zero m)) volume :=
    (memLp_one_iff_integrable.mp hd₁).congr hd.symm
  have h₃ : MemLp (ρ.val (MultiIndex.zero m)) 3 volume :=
    (memLp_congr_ae hd.symm).mp hd₃
  have hb := coulombPotential_contDiff_of_sobolev ρ h₁ h₃
  obtain ⟨B, hB, hbound⟩ := exists_coulombPotential_derivative_bound m
  let C : MultiIndex m → ℝ := fun _ => B *
    ((∫ x, ‖ρ.val (MultiIndex.zero m) x‖) + ‖ρ‖)
  have hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂volume,
      ‖coefficientDerivative γ (coulombPotential (ρ.val (MultiIndex.zero m))) x‖ ≤ C γ :=
    fun γ => Eventually.of_forall (hbound ρ h₁ h₃ γ)
  let w := finiteSobolevMultiplication (coulombPotential (ρ.val (MultiIndex.zero m))) hb C hC v
  have heq (x : ℝ³) :
      coulombPotential (ρ.val (MultiIndex.zero m)) x = coulombPotential d x := by
    unfold coulombPotential
    exact integral_congr_ae (hd.mono (fun y hy => congrArg (fun z : ℂ => (‖x - y‖⁻¹ : ℂ) * z) hy))
  refine ⟨w, ?_⟩
  filter_upwards [finiteSobolevMultiplication_zeroth_ae
    (coulombPotential (ρ.val (MultiIndex.zero m))) hb C hC v] with x hx
  change w.val (MultiIndex.zero m) x = _
  rw [hx, heq]

private lemma unit_real_ae : ∀ᵐ x ∂volume,
    (unitChoquard.val (MultiIndex.zero 1) x).im = 0 := by
  filter_upwards [unitChoquard_zeroth_ae] with x hx
  rw [hx]
  exact unitChoquardRepresentative_im x

private lemma unit_cross_ae (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0) :
    (fun x => (crossDensity unitChoquard h x : ℂ)) =ᵐ[volume]
      (fun x => unitChoquardRepresentative x * h.val (MultiIndex.zero 1) x) := by
  filter_upwards [unitChoquard_zeroth_ae, hr] with x hx hy
  change ((star (unitChoquard.val (MultiIndex.zero 1) x) *
    h.val (MultiIndex.zero 1) x).re : ℂ) = _
  rw [hx, unitChoquardRepresentative_radial_profile]
  have hs : star (unitChoquardRadialProfile ‖x‖ : ℂ) =
      (unitChoquardRadialProfile ‖x‖ : ℂ) := by simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hs]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  · simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, hy, zero_mul, mul_zero, add_zero]

private lemma unit_density_coulomb_eq (x : ℝ³) :
    coulombPotential (fun y => (electronDensity unitChoquard y : ℂ)) x =
      unitChoquardPotential x := by
  unfold unitChoquardPotential coulombPotential
  apply integral_congr_ae
  filter_upwards [unitChoquard_zeroth_ae] with y hy
  change (‖x - y‖⁻¹ : ℂ) * ((‖unitChoquard.val (MultiIndex.zero 1) y‖ ^ 2 : ℝ) : ℂ) = _
  rw [hy]
  simp only [Complex.ofReal_pow]

/-- Both the local and nonlocal terms in the linearized equation belong to Hᵐ. -/
theorem exists_unitLinearizedSource_order {m : ℕ} (hm : 2 ≤ m)
    (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = h.val (MultiIndex.zero 1)) :
    ∃ f : WeakSpace m, f.val (MultiIndex.zero m) = unitLinearizedSource h := by
  let q := unitChoquardOrder m
  let ρQ := product hm q q
  have hρQ : ρQ.val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => (electronDensity unitChoquard x : ℂ)) :=
    product_square_eq_coulombDensity hm unitChoquard q (unitChoquardOrder_zero m) unit_real_ae
  obtain ⟨A, hA⟩ := coulomb_product_order ρQ _ hρQ
    (memLp_electronDensity_one unitChoquard).ofReal
    (memLp_electronDensity_three unitChoquard).ofReal v
  let ρh := product hm q v
  have hprod : ρh.val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => unitChoquardRepresentative x * h.val (MultiIndex.zero 1) x) := by
    filter_upwards [product_zeroth_ae hm q v, unitChoquardOrder_zeroth_ae m] with x hx hy
    rw [hv] at hx
    rw [hx, hy]
  have hρh : ρh.val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => (crossDensity unitChoquard h x : ℂ)) :=
    hprod.trans (unit_cross_ae h hr).symm
  obtain ⟨B, hB⟩ := coulomb_product_order ρh _ hρh
    (crossDensity_memLp_one unitChoquard h).ofReal
    (crossDensity_memLp_three unitChoquard h).ofReal q
  let f : WeakSpace m := A + (2 : ℂ) • B
  refine ⟨f, ?_⟩
  have he : f.val (MultiIndex.zero m) = A.val (MultiIndex.zero m) +
      (2 : ℂ) • B.val (MultiIndex.zero m) := rfl
  rw [he]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (A.val (MultiIndex.zero m)) ((2 : ℂ) • B.val (MultiIndex.zero m)),
    Lp.coeFn_smul (2 : ℂ) (B.val (MultiIndex.zero m)), hA, hB,
    unitChoquardOrder_zeroth_ae m, unitLinearizedSource_ae h] with x ha hs hax hbx hqx hfx
  rw [ha]
  simp only [Pi.add_apply]
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hax, hbx, hfx, hv, hqx, unit_density_coulomb_eq]
  rfl

/-- Elliptic regularity for a real weak solution of L₊v = 0. -/
theorem unitLinearized_bootstrap_step {m : ℕ} (hm : 2 ≤ m)
    (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (v : WeakSpace m)
    (hv : v.val (MultiIndex.zero m) = h.val (MultiIndex.zero 1))
    (hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (unitLinearizedSource h)) :
    ∃ w : WeakSpace (m + 2),
      w.val (MultiIndex.zero (m + 2)) = h.val (MultiIndex.zero 1) := by
  obtain ⟨f, hf⟩ := exists_unitLinearizedSource_order hm h hr v hv
  have hweak : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (f.val (MultiIndex.zero m)) := by
    rw [hf]
    exact hw
  obtain ⟨w, hw, _⟩ := exists_weakSpace_of_weakLaplacianEquation 1 (by norm_num)
    (h.val (MultiIndex.zero 1)) f hweak
  exact ⟨w, hw⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

theorem exists_unitLinearized_even_order
    (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (unitLinearizedSource h)) :
    ∀ n : ℕ, ∃ v : WeakSpace (2 * n + 2),
      v.val (MultiIndex.zero (2 * n + 2)) = h.val (MultiIndex.zero 1) := by
  intro n
  induction n with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_add] using exists_sobolev_two_of_unit_linearized_weak h hw
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨f, hf⟩ := exists_unitLinearizedSource_order (m := 2 * n + 2) (by omega) h hr v hv
    have hweak : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1))
        (f.val (MultiIndex.zero (2 * n + 2))) := by rw [hf]; exact hw
    obtain ⟨g, hg, _⟩ := exists_weakSpace_of_weakLaplacianEquation 1 (by norm_num)
      (h.val (MultiIndex.zero 1)) f hweak
    have hidx : 2 * n + 2 + 2 = 2 * (n + 1) + 2 := by omega
    change ∃ v : WeakSpace (2 * (n + 1) + 2),
      v.val (MultiIndex.zero (2 * (n + 1) + 2)) = h.val (MultiIndex.zero 1)
    rw [← hidx]
    exact ⟨g, hg⟩

theorem exists_unitLinearized_all_orders
    (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (unitLinearizedSource h))
    (m : ℕ) : ∃ v : WeakSpace m, v.val (MultiIndex.zero m) = h.val (MultiIndex.zero 1) := by
  obtain ⟨v, hv⟩ := exists_unitLinearized_even_order h hr hw m
  obtain ⟨w, hw⟩ := exists_weakSpace_of_order_le (n := m) (m := 2 * m + 2) (by omega) v
  exact ⟨w, hw.trans hv⟩

/-- Smoothness and reality of an weak null vector are conclusions. -/
theorem exists_unitLinearized_smooth_real
    (h : WeakSpace 1)
    (hr : ∀ᵐ x ∂volume, (h.val (MultiIndex.zero 1) x).im = 0)
    (hw : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) (unitLinearizedSource h)) :
    ∃ P : ℝ³ → ℝ, ContDiff ℝ ∞ P ∧
      h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)) := by
  obtain ⟨φ, hφae, hφ, _⟩ := exists_smooth_representative_of_all_sobolev_orders
    (h.val (MultiIndex.zero 1)) (exists_unitLinearized_all_orders h hr hw)
  have him : (fun x => (φ x).im) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    filter_upwards [hφae, hr] with x hx hy
    rw [hx]
    exact hy
  have himzero : ∀ x, (φ x).im = 0 := fun x =>
    congrFun (continuous_eq_of_ae_eq_volume (Complex.continuous_im.comp hφ.continuous) continuous_const him) x
  refine ⟨fun x => (φ x).re, Complex.reCLM.contDiff.comp hφ, ?_⟩
  filter_upwards [hφae] with x hx
  rw [← hx]
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using himzero x

end StrongCoupling.Pekar

end
