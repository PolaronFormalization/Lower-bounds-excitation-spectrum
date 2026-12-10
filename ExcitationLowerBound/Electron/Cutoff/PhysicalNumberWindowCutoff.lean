import ExcitationLowerBound.Electron.Cutoff.PhysicalProjectedEnergy
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Physical Number Window Cutoff
-/

section

/-! Sharp projected-energy error on actual physical energy and number windows.
Signed ultraviolet averaging uses the global mixed estimate, and the finite
mode loss reuses the existing number-window residual estimate. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
variable {J : Type*}
local notation "cv" => dilationAmplitude (2*Real.pi)

private theorem physicalFourierAmplitude_pos : 0 < cv := by
  unfold dilationAmplitude
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The ultraviolet constant depends
only on the actual physical energy window, before all alpha and cutoffs. -/
theorem physicalProjectedEnergyAt_integral_bound (b : HilbertBasis J ℂ OneBoson) (E C₀ : ℝ) (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α Λ h L : ℝ) (hα : 1 ≤ α)
      (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L) (u : FreeFormDomain),
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ E*‖u.val‖^2 →
      ‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 ≤ C₀*α^2*‖u.val‖^2 →
      Integrable (fun y : Spatial.EuclideanSpace3 => physicalProjectedEnergyAt b α Λ h L hΛ y u) volume ∧
      (∫ y : Spatial.EuclideanSpace3, physicalProjectedEnergyAt b α Λ h L hΛ y u ∂volume) ≤
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
          (show freeFormOperator.domain from u)).re + electronLocalizationIMSError L u +
          (C/Real.sqrt Λ)*‖u.val‖^2 +
          (cv*(2*Real.sqrt C₀*momentumCubeErrorConstant))*L*h*Real.sqrt Λ*‖u.val‖^2 := by
  obtain ⟨B,hB,htail⟩ := physical_energy_sublevel_fourier_uv_tail b E
  refine ⟨cv*B,mul_nonneg physicalFourierAmplitude_pos.le hB,?_⟩
  intro α Λ h L hα hΛ hh hL u hE hN
  let v := fullSpaceFockFourierFormInput b u
  let t : ℂ := constructionLimitForm 1 (by norm_num) v v - uvCutoffForm 1 Λ (by norm_num) hΛ v v
  let R := residualFieldDiagonalAt Λ h L hΛ v
  have ht := htail α Λ hα hΛ u hE
  have hn : ‖physicalNumberPower (1/2) (uniformRootInput v)‖ =
      ‖physicalNumberPower (1/2) (uniformRootInput u)‖ :=
    (congrArg norm (fullSpaceFockFourierFormInput_number b u)).trans ((fullSpaceFockFourier b).norm_map _)
  have hm : ‖v.val‖ = ‖u.val‖ := (fullSpaceFockFourier b).norm_map _
  have hNv : ‖physicalNumberPower (1/2) (uniformRootInput v)‖^2 ≤ C₀*α^2*‖v.val‖^2 := by
    rw [hn,hm]
    exact hN
  have hinput : (⟨v.val,(uniformRootInput v).property⟩ : (physicalNumberPower (1/2 : ℝ)).domain) =
      uniformRootInput v := Subtype.ext rfl
  have hR := residualFieldDiagonalAt_integral_bound Λ h L α C₀ hΛ hh hL (by linarith) hC
    v (uniformRootInput v).property (by rw [hinput]; exact hNv)
  have hi := physicalProjectedEnergyAt_integral b α hα Λ h L C₀ hΛ hh hL hC u hN
  have ha : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hac : 0 ≤ α⁻¹*cv := mul_nonneg ha physicalFourierAmplitude_pos.le
  have hUV : (α⁻¹*cv)*t.re ≤ ((cv*B)/Real.sqrt Λ)*‖u.val‖^2 := by
    calc
      _ ≤ (α⁻¹*cv)*‖t‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm t) hac
      _ = cv*(α⁻¹*‖t‖) := by ring
      _ ≤ cv*((B/Real.sqrt Λ)*‖u.val‖^2) := mul_le_mul_of_nonneg_left ht physicalFourierAmplitude_pos.le
      _ = _ := by ring
  have hRsign : (∫ y, R y ∂volume).re ≤ ∫ y, ‖R y‖ ∂volume :=
    (Complex.re_le_norm _).trans (norm_integral_le_integral_norm R)
  have hResidual : (α⁻¹*cv)*(∫ y, R y ∂volume).re ≤
      (cv*(2*Real.sqrt C₀*momentumCubeErrorConstant))*L*h*Real.sqrt Λ*‖u.val‖^2 := by
    calc
      _ ≤ (α⁻¹*cv)*(∫ y, ‖R y‖ ∂volume) := mul_le_mul_of_nonneg_left hRsign hac
      _ = cv*(α⁻¹*(∫ y, ‖R y‖ ∂volume)) := by ring
      _ ≤ cv*((2*Real.sqrt C₀*momentumCubeErrorConstant)*L*h*Real.sqrt Λ*‖v.val‖^2) :=
        mul_le_mul_of_nonneg_left hR.2 physicalFourierAmplitude_pos.le
      _ = _ := by rw [hm]; ring
  refine ⟨hi.1,?_⟩
  calc
    _ = (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re + electronLocalizationIMSError L u +
        (α⁻¹*cv)*t.re + (α⁻¹*cv)*(∫ y, R y ∂volume).re := hi.2
    _ ≤ _ := add_le_add (add_le_add (le_refl _) hUV) hResidual

/-- Hard spectral support for the original N is precisely vanishing of its
integer-sector coordinates above B. Its Nhalf norm bound is a consequence,
not an extra assumption in the concentration theorem. -/
theorem physicalNumberHalf_norm_sq_le_of_sectorWindow
    (B : ℝ) (_hB : 0 ≤ B) (u : (physicalNumberPower (1/2 : ℝ)).domain)
    (hs : ∀ n : ℕ, B < (n : ℝ) → bochnerCoordinate volume Sector n u.val = 0) :
    ‖physicalNumberPower (1/2) u‖^2 ≤ B*‖u.val‖^2 := by
  let w := electronBosonUnitary.symm u.val
  let z : (scalarDiagonal ElectronSector (numberPowerCoefficient (1/2))).domain :=
    bochnerDiagonalInput volume Sector (numberPowerCoefficient (1/2)) u
  have hz := bochnerDiagonal_norm_eq (numberPowerCoefficient (1/2)) u z rfl
  have hsumm : Summable (fun n => (numberPowerCoefficient (1/2) n)^2*‖w n‖^2) :=
    (scalarDiagonal_domain_iff ElectronSector (numberPowerCoefficient (1/2)) w).mp z.property
  have hw : Summable (fun n => ‖w n‖^2) := (memℓp_two_iff_sq _).mp (lp.memℓp w)
  have hmajor := hw.mul_left B
  have hp (n : ℕ) : (numberPowerCoefficient (1/2) n)^2*‖w n‖^2 ≤ B*‖w n‖^2 := by
    rw [rootNumberCoefficient,Real.sq_sqrt (Nat.cast_nonneg n)]
    by_cases hn : (n : ℝ) ≤ B
    · exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    · have hnz : w n = 0 :=
        (bochnerUnitary_symm_coordinate volume Sector u.val n).trans (hs n (lt_of_not_ge hn))
      simp [hnz]
  calc
    ‖physicalNumberPower (1/2) u‖^2 = ‖scalarDiagonal ElectronSector (numberPowerCoefficient (1/2)) z‖^2 :=
      congrArg (fun r : ℝ => r^2) hz
    _ = ∑' n, (numberPowerCoefficient (1/2) n)^2*‖w n‖^2 := scalarDiagonal_norm_sq _ _ _
    _ ≤ ∑' n, B*‖w n‖^2 := hsumm.tsum_le_tsum hp hmajor
    _ = B*‖w‖^2 := by rw [tsum_mul_left,← lp_norm_sq]
    _ = B*‖u.val‖^2 := by rw [(electronBosonUnitary.symm).norm_map u.val]

/-- The existing literal finite-sector projector supplies this hard support
criterion; no new spectral projector or Fock carrier is introduced. -/
theorem physicalSectorWindow_of_cutoff (B : ℝ) (m : ℕ) (hm : (m : ℝ) ≤ B)
    (u : ElectronPhononSpace) (hu : (cutoff Sector m).compLp u = u) :
    ∀ n : ℕ, B < (n : ℝ) → bochnerCoordinate volume Sector n u = 0 := by
  intro n hn
  have hmn : m < n := by exact_mod_cast (hm.trans_lt hn)
  have he := congrArg (bochnerCoordinate volume Sector n) hu
  rw [bochnerCoordinate_cutoff,ite_eq_right (Nat.not_le.mpr hmn)] at he
  exact he.symm

/-- Averaged approximation: original physical norm one, literal
hard number support, and physical energy at most e+epsilon. The constant is
chosen before all alpha/localization/projection parameters. -/
theorem physicalProjectedEnergyAt_integral_le_of_numberWindow (b : HilbertBasis J ℂ OneBoson)
    (e C₀ : ℝ) (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α Λ h L ε : ℝ) (hα : 1 ≤ α) (hΛ : 1 ≤ Λ)
      (hh : 0 < h) (_hhΛ : h ≤ Λ) (hL : 1 ≤ L) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
      (u : FreeFormDomain), ‖u.val‖ = 1 →
      (∀ n : ℕ, C₀*α^2 < (n : ℝ) → bochnerCoordinate volume Sector n u.val = 0) →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ e+ε →
      Integrable (fun y : Spatial.EuclideanSpace3 =>
        physicalProjectedEnergyAt b α Λ h L (lt_of_lt_of_le zero_lt_one hΛ) y u) volume ∧
      (∫ y : Spatial.EuclideanSpace3,
        physicalProjectedEnergyAt b α Λ h L (lt_of_lt_of_le zero_lt_one hΛ) y u ∂volume) ≤
        e+ε+C*(L⁻¹^2+1/Real.sqrt Λ+L*h*Real.sqrt Λ) := by
  obtain ⟨B,hB,hbound⟩ := physicalProjectedEnergyAt_integral_bound b (e+1) C₀ hC
  let d := ∑ j : Fin 3, ∫ z : Spatial.EuclideanSpace3, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  let D := cv*(2*Real.sqrt C₀*momentumCubeErrorConstant)
  have hd : 0 ≤ d := Finset.sum_nonneg (fun j _ => integral_nonneg (fun z => sq_nonneg _))
  have hD : 0 ≤ D := mul_nonneg physicalFourierAmplitude_pos.le
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg _)) momentumCubeErrorConstant_nonneg)
  let C := 1+d+B+D
  have hCp : 0 < C := by dsimp [C]; linarith
  have hdC : d ≤ C := by dsimp [C]; linarith
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith
  refine ⟨C,hCp,?_⟩
  intro α Λ h L ε hα hΛ hh hhΛ hL hε0 hε1 u hnorm hsupp henergy
  have hN := physicalNumberHalf_norm_sq_le_of_sectorWindow (C₀*α^2)
    (mul_nonneg hC (sq_nonneg α)) (uniformRootInput u) hsupp
  have hE : (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ (e+1)*‖u.val‖^2 := by
    rw [hnorm,one_pow,mul_one]
    linarith
  have hi := hbound α Λ h L hα (lt_of_lt_of_le zero_lt_one hΛ) hh
    (lt_of_lt_of_le zero_lt_one hL) u hE hN
  have hbase : (∫ y : Spatial.EuclideanSpace3,
      physicalProjectedEnergyAt b α Λ h L (lt_of_lt_of_le zero_lt_one hΛ) y u ∂volume) ≤
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re + L⁻¹^2*d+B/Real.sqrt Λ+D*L*h*Real.sqrt Λ := by
    simpa only [electronLocalizationIMSError,hnorm,one_pow,mul_one] using hi.2
  have heL : L⁻¹^2*d ≤ C*L⁻¹^2 := by
    calc
      _ = d*L⁻¹^2 := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hdC (sq_nonneg _)
  have heUV : B/Real.sqrt Λ ≤ C*(1/Real.sqrt Λ) := by
    calc
      _ = B*(Real.sqrt Λ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ C*(Real.sqrt Λ)⁻¹ := mul_le_mul_of_nonneg_right hBC (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = _ := by ring
  have heP : D*L*h*Real.sqrt Λ ≤ C*(L*h*Real.sqrt Λ) := by
    calc
      _ = D*(L*h*Real.sqrt Λ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDC
        (mul_nonneg (mul_nonneg (zero_le_one.trans hL) hh.le) (Real.sqrt_nonneg _))
  refine ⟨hi.1,?_⟩
  calc
    _ ≤ e+ε+L⁻¹^2*d+B/Real.sqrt Λ+D*L*h*Real.sqrt Λ :=
      hbase.trans (add_le_add (add_le_add (add_le_add henergy (le_refl _)) (le_refl _)) (le_refl _))
    _ ≤ e+ε+C*L⁻¹^2+C*(1/Real.sqrt Λ)+C*(L*h*Real.sqrt Λ) :=
      add_le_add (add_le_add (add_le_add (le_refl (e+ε)) heL) heUV) heP
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact reverse direction for the original number-sector support criterion.
The natural floor is valid for every nonnegative real number threshold. -/
theorem cutoff_of_physicalSectorWindow (B : ℝ) (hB : 0 ≤ B)
    (u : ElectronPhononSpace)
    (hu : ∀ n : ℕ, B < (n:ℝ) → bochnerCoordinate volume Sector n u = 0) :
    (cutoff Sector ⌊B⌋₊).compLp u = u := by
  apply bochnerCoordinate_ext volume Sector
  intro n
  rw [bochnerCoordinate_cutoff]
  by_cases hn : n ≤ ⌊B⌋₊
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn]
    exact (hu n ((Nat.floor_lt hB).mp (Nat.lt_of_not_ge hn))).symm

theorem physicalSectorWindow_iff_cutoff (B : ℝ) (hB : 0 ≤ B) (u : ElectronPhononSpace) :
    (∀ n : ℕ, B < (n:ℝ) → bochnerCoordinate volume Sector n u = 0) ↔
      (cutoff Sector ⌊B⌋₊).compLp u = u :=
  ⟨cutoff_of_physicalSectorWindow B hB u,
    physicalSectorWindow_of_cutoff B ⌊B⌋₊ (Nat.floor_le hB) u⟩

end Spatial.Analysis

end
end
