import ExcitationLowerBound.Coherent.Measure.CoherentFieldEnergyStability
import ExcitationLowerBound.Coherent.Measure.CoherentJointLaw
import ExcitationLowerBound.Coherent.Ordering.CoherentWeightedElectronForms
import ExcitationLowerBound.Electron.Cutoff.PhysicalNumberWindowCutoff
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.FieldEnergy
import StrongCoupling.Classical.Stability.Field
import StrongCoupling.Spatial.Basic

/-!
# Coherent Energy Budget
-/

section

/-! Assembly of the original projected physical energy with the actual
localized coherent law, keeping the complementary number energy. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J I K : Type*} [Countable I]

/-- The coherent electron kinetic resolution is the original radial kinetic
energy after integration, by the already verified physical IMS identities. -/
theorem finiteLocalizedCoherentGraphSection_radial_energy_resolution {d : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (u : FreeFormDomain) (hcut : (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (u.val : ElectronPhononSpace)) :
    (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ∑ j : Fin 3,
      ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
      ∫ y : Spatial.EuclideanSpace3, electronLocalizationRadialEnergy L y u := by
  rw [(finiteLocalizedCoherentGraphSection_joint_kinetic_resolution b L α hL hα N u hcut G hG).2,
    (localizedElectronSobolevGraph_kinetic_resolution b L hL u G hG).2,
    (electronLocalization_form_radial_integral L hL u).2]
  have hb : ‖freeMomentumModulus
      ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2 =
      ∑ j : Fin 3, ‖momentumOperator (H := BosonicFockSpace) j
        ⟨u.val,(electronLocalization_form_momentum_domination j u).choose⟩‖^2 := by
    apply freeMomentumModulus_norm_sq_of_graph
    intro j
    exact (momentumOperator (H := BosonicFockSpace) j).mem_graph
      ⟨u.val,(electronLocalization_form_momentum_domination j u).choose⟩
  rw [hb]

private theorem isolate_interaction (i q k n a v : ℝ)
    (hi : i = -a*v) (hq : q = k+n-a*v) : i = q-k-n := by linarith

theorem coherentPotentialPairing_physical_energy_ae
    (B : HilbertBasis K ℂ OneBoson) (Λ h L α : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L) (hα : 0 < α)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (N : ℕ) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (fullSpaceFockFourierFormInput B u).val)
    (hcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (α^2/Real.pi)^(momentumCubeModeCount Λ h hΛ) *
        (∫ z, coherentPotentialPairing b e L α N G (y,z)) =
      physicalProjectedEnergyAt B α Λ h L hΛ y u - electronLocalizationRadialEnergy L y (fullSpaceFockFourierFormInput B u) -
        α⁻¹^2*‖physicalNumberPower (1/2)
          ⟨electronLocalization L y (fullSpaceFockFourierFormInput B u).val,electronLocalization_form_rootNumber_domain L y (fullSpaceFockFourierFormInput B u)⟩‖^2 := by
  let v := fullSpaceFockFourierFormInput B u
  filter_upwards [electronLocalization_form_domain_ae L hL v] with y hy
  let uy : FreeFormDomain := ⟨electronLocalization L y v.val,hy⟩
  let R := grossFormRootMap uy
  have ha : (show ElectronPhononSpace from fiberPhysicalRootInput R) =
      electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
    rw [hG]
    exact (grossFormRootMap_value uy).trans (freeFormDomainInclusion_apply uy)
  have hi := (coherentPotentialPairing_projected_resolution Λ h L α hΛ hα b hb e N G hcut y R ha).2
  have hq := physicalProjectedEnergyAt_eq_field B α Λ h L hΛ hh hL y u hy
  rw [ha,hG] at hi
  exact isolate_interaction _ _ _ _ _ _ hi hq

/-- Integrating the actual projected interaction is legitimate: joint absolute
integrability was proved on the original form state before this identity. -/
theorem coherentPotentialPairing_physical_energy_integral
    (B : HilbertBasis K ℂ OneBoson) (Λ h L α : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L) (hα : 0 < α)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (N : ℕ) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (fullSpaceFockFourierFormInput B u).val)
    (hcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hq : Integrable (fun y : Spatial.EuclideanSpace3 => physicalProjectedEnergyAt B α Λ h L hΛ y u)) :
    (α^2/Real.pi)^(momentumCubeModeCount Λ h hΛ) *
      (∫ p : Spatial.EuclideanSpace3 × (Fin (momentumCubeModeCount Λ h hΛ) → ℂ),
        coherentPotentialPairing b e L α N G p
          ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
      (∫ y : Spatial.EuclideanSpace3, physicalProjectedEnergyAt B α Λ h L hΛ y u) -
        (∫ y : Spatial.EuclideanSpace3, electronLocalizationRadialEnergy L y (fullSpaceFockFourierFormInput B u)) -
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput (fullSpaceFockFourierFormInput B u))‖^2 := by
  let v := fullSpaceFockFourierFormInput B u
  have hvcut : (cutoff Sector N).compLp (v.val : ElectronPhononSpace) = v.val := by
    rw [← hG]; exact hcut
  have hi := coherentPotentialPairing_integrable b e L α hL hα N v hvcut G hG
  have he := coherentPotentialPairing_physical_energy_ae B Λ h L α hΛ hh hL hα b hb e N u G hG hcut
  have hk := electronLocalization_form_radial_integral L hL v
  have hn := electronLocalization_form_rootNumber_integral L hL v (uniformRootInput v).property
  rw [integral_prod _ hi,← integral_const_mul]
  rw [integral_congr_ae he]
  have hs := integral_sub (hq.sub hk.1) (hn.1.const_mul (α⁻¹^2))
  have hsk := integral_sub hq hk.1
  calc
    _ = (∫ y : Spatial.EuclideanSpace3, physicalProjectedEnergyAt B α Λ h L hΛ y u -
        electronLocalizationRadialEnergy L y v) -
        ∫ y : Spatial.EuclideanSpace3, α⁻¹^2*‖physicalNumberPower (1/2)
          ⟨electronLocalization L y v.val,electronLocalization_form_rootNumber_domain L y v⟩‖^2 := hs
    _ = ((∫ y : Spatial.EuclideanSpace3, physicalProjectedEnergyAt B α Λ h L hΛ y u) -
        ∫ y : Spatial.EuclideanSpace3, electronLocalizationRadialEnergy L y v) -
        α⁻¹^2*(∫ y : Spatial.EuclideanSpace3, ‖physicalNumberPower (1/2)
          ⟨electronLocalization L y v.val,electronLocalization_form_rootNumber_domain L y v⟩‖^2) := by
      exact congrArg₂ (fun a c : ℝ => a-c) hsk (integral_const_mul _ _)
    _ = _ := congrArg (fun r : ℝ =>
      ((∫ y : Spatial.EuclideanSpace3, physicalProjectedEnergyAt B α Λ h L hΛ y u) -
        ∫ y : Spatial.EuclideanSpace3, electronLocalizationRadialEnergy L y v) - α⁻¹^2*r) hn.2

private theorem assemble_energy_resolution (C a m k p f q n K T D : ℝ)
    (hk : C*k = K) (hp : C*p = q-K-a*n) (hf : T+C*f = a*n+D*a*m) :
    T+C*(k+p+f) = q+D*a*m := by nlinarith only [hk,hp,hf]

/-- Exact original physical projected-energy identity, retaining Q energy.
All operators, the physical Fourier amplitude, and the ordering correction are
those of the original state; no energy estimate is used in this identity. -/
theorem coherent_physical_projected_energy_resolution
    (B : HilbertBasis K ℂ OneBoson) (Λ h L α : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L) (hα : 0 < α)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (N : ℕ) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hUG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (fullSpaceFockFourierFormInput B u).val)
    (hcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hq : Integrable (fun y : Spatial.EuclideanSpace3 => physicalProjectedEnergyAt B α Λ h L hΛ y u)) :
    (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y) +
      (α^2/Real.pi)^(momentumCubeModeCount Λ h hΛ) *
      ((∫ p : Spatial.EuclideanSpace3 × (Fin (momentumCubeModeCount Λ h hΛ) → ℂ), ∑ j : Fin 3,
          ‖(finiteLocalizedCoherentGraphSection b L α N G p).val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2
            ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) +
        (∫ p : Spatial.EuclideanSpace3 × (Fin (momentumCubeModeCount Λ h hΛ) → ℂ),
          coherentPotentialPairing b e L α N G p
            ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) +
        (∫ p : Spatial.EuclideanSpace3 × (Fin (momentumCubeModeCount Λ h hΛ) → ℂ),
          ‖coherentClassicalField b p‖^2 *
            ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
            ∂((volume : Measure Spatial.EuclideanSpace3).prod volume))) =
      (∫ y : Spatial.EuclideanSpace3, physicalProjectedEnergyAt B α Λ h L hΛ y u) +
        (momentumCubeModeCount Λ h hΛ:ℝ)*(α^2)⁻¹*‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  let v := fullSpaceFockFourierFormInput B u
  have hvcut : (cutoff Sector N).compLp (v.val : ElectronPhononSpace) = v.val := by
    rw [← hG]; exact hcut
  have hk := finiteLocalizedCoherentGraphSection_radial_energy_resolution b L α hL hα N v hvcut G hG
  have hp := coherentPotentialPairing_physical_energy_integral B Λ h L α hΛ hh hL hα b hb e N u G hG hcut hq
  have hf := unshiftedLocalizedCoherentSection_complement_field_resolution b L α hL hα N U G hUG hcut
  have hn := electronNumberGraph_numberHalf_physical U (uniformRootInput v) (hUG.trans hG)
  rw [hn] at hf
  rw [inv_pow] at hp
  exact assemble_energy_resolution _ _ _ _ _ _ _ _ _ _ _ hk hp hf

private theorem add_variational_resolution (t E I q D : ℝ)
    (he : E ≤ I) (hi : t+I = q+D) : t+E ≤ q+D := by linarith only [he,hi]

/-- The actual coherent field law lower-bounds the original physical projected
energy while retaining the complementary number term. -/
theorem coherent_physical_projected_energy_variational
    (B : HilbertBasis K ℂ OneBoson) (Λ h L α : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L) (hα : 0 < α)
    (b : HilbertBasis (Fin (momentumCubeModeCount Λ h hΛ) ⊕ J) ℂ OneBoson)
    (hb : ∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h hΛ j)
    (e : HilbertBasis I ℂ (complementOccupationFock b)) (N : ℕ) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hUG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (fullSpaceFockFourierFormInput B u).val)
    (hcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hq : Integrable (fun y : Spatial.EuclideanSpace3 => physicalProjectedEnergyAt B α Λ h L hΛ y u)) :
    (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y) +
      (∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f
        ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ≤
      (∫ y : Spatial.EuclideanSpace3, physicalProjectedEnergyAt B α Λ h L hΛ y u) +
        (momentumCubeModeCount Λ h hΛ:ℝ)*(α^2)⁻¹*‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR proof started" *> out.flush)
  let v := fullSpaceFockFourierFormInput B u
  have hvcut : (cutoff Sector N).compLp (v.val : ElectronPhononSpace) = v.val := by rw [← hG]; exact hcut
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR stage 1" *> out.flush)
  have hv := unshiftedLocalizedCoherentSection_integrated_variational b e L α hL hα N v hvcut G hG
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR stage 2" *> out.flush)
  change (∫ p : Spatial.EuclideanSpace3 × (Fin (momentumCubeModeCount Λ h hΛ) → ℂ),
      StrongCoupling.Pekar.fieldEnergy (coherentClassicalField b p)*
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) ≤ _ at hv
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR stage 3" *> out.flush)
  have hC : 0 ≤ (α^2/Real.pi)^(momentumCubeModeCount Λ h hΛ) := by positivity
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR stage 4" *> out.flush)
  have hvar := mul_le_mul_of_nonneg_left hv hC
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR stage 5: multiplication" *> out.flush)
  have hmean := localizedCoherentFieldLaw_pekarEnergy_expectation b L α N G hcut
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR stage 6: law expectation" *> out.flush)
  have hexact := coherent_physical_projected_energy_resolution B Λ h L α hΛ hh hL hα b hb e N u G U hUG hG hcut hq
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR stage 7: physical identity" *> out.flush)
  have he := hmean.le.trans hvar
  run_tac do Lean.Core.liftIOCore <| (IO.getStdout >>= fun out => out.putStrLn "VAR stage 8: field inequality" *> out.flush)
  exact add_variational_resolution _ _ _ _ _ he hexact

end Spatial.Analysis

end
end

section

/-! The retained omitted-mode energy budget on original physical
hard-cutoff states. All graph representatives and probability assertions are
derived from that state, and the complementary number term is retained. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {K J : Type*}

/-- The original Fock Fourier unitary preserves the original finite-sector
cutoff. Reuse its already verified fiberwise cutoff covariance. -/
theorem fullSpaceFockFourier_numberSupport (B : HilbertBasis K ℂ OneBoson)
    (N : ℕ) (u : ElectronPhononSpace) (hu : (cutoff Sector N).compLp u = u) :
    (cutoff Sector N).compLp (fullSpaceFockFourier B u) = fullSpaceFockFourier B u := by
  have hc := (cutoff Sector N).coeFn_compLp u
  rw [hu] at hc
  apply Lp.ext
  filter_upwards [(cutoff Sector N).coeFn_compLp (fullSpaceFockFourier B u),
    fullSpaceFockFourier_ae B u,hc] with x ho hf hu
  rw [ho,hf,← fockPhysicalFourier_cutoff,← hu]

private theorem retained_budget_consequences (t E D A τ : ℝ)
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hτ : 0 < τ)
    (hb : t+E ≤ A) (hs : τ*D ≤ E) : t ≤ A ∧ D ≤ A/τ := by
  constructor
  · linarith
  · apply (le_div_iff₀ hτ).mpr
    nlinarith only [ht,hb,hs]

private theorem budget_of_projected_source (t E q d ε err e : ℝ)
    (hv : t+E ≤ q+d) (hq : q ≤ e+ε+err) : t+(E-e) ≤ ε+err+d := by
  linarith only [hv,hq]

/-- The full retained budget, orbital proximity and all required moments.
The constant is chosen before alpha and all localization/projection scales. -/
theorem coherentEnergyBudget (B : HilbertBasis K ℂ OneBoson) (C₀ : ℝ) (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α Λ h L ε : ℝ) (hα : 1 ≤ α) (hΛ : 1 ≤ Λ)
      (hh : 0 < h) (hhΛ : h ≤ Λ) (hL : 1 ≤ L) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
      (b : HilbertBasis (Fin (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ)) ⊕ J) ℂ OneBoson),
      (∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h (lt_of_lt_of_le zero_lt_one hΛ) j) →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      ∃ G : ResidualElectronSobolevSpace BosonicFockSpace,
      ∃ U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
        G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (fullSpaceFockFourierFormInput B u).val ∧
        (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) ∧
        let law := localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        let tQ := (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y)
        let A := ε+C*(L⁻¹^2+1/Real.sqrt Λ+L*h*Real.sqrt Λ) +
          (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*(α^2)⁻¹
        IsProbabilityMeasure law ∧
        Integrable (localizedComplementNumberEnergy b L U) ∧
        Integrable (fun f : Spatial.OnePhonon => StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1) law ∧
        Integrable (fun f : Spatial.OnePhonon => (StrongCoupling.Pekar.fieldOrbitDistance f)^2) law ∧
        tQ+(∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1 ∂law) ≤ A ∧
        tQ ≤ A ∧
        (∫ f : Spatial.OnePhonon, (StrongCoupling.Pekar.fieldOrbitDistance f)^2 ∂law) ≤ A/StrongCoupling.Pekar.fieldStabilityConstant ∧
        (∀ m : ℕ, 1 ≤ m → Integrable (fun f : Spatial.OnePhonon => ‖f‖^(2*m)) law ∧
          (∫ f : Spatial.OnePhonon, ‖f‖^(2*m) ∂law) ≤
            (C₀+((momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)+m)*(α^2)⁻¹)^m) := by
  obtain ⟨C,hCp,hsource⟩ := physicalProjectedEnergyAt_integral_le_of_numberWindow B (StrongCoupling.Pekar.massEnergy 1) C₀ hC
  refine ⟨C,hCp,?_⟩
  intro α Λ h L ε hα hΛ hh hhΛ hL hε0 hε1 b hb N hN u hunit hcut henergy
  have ha : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let : Countable J := countable_coherentComplementIndex b
  let e := coherentResidualHilbertBasis b
  let v := fullSpaceFockFourierFormInput B u
  have hvcut : (cutoff Sector N).compLp (v.val : ElectronPhononSpace) = v.val :=
    fullSpaceFockFourier_numberSupport B N u.val hcut
  have hvunit : ‖(v.val : ElectronPhononSpace)‖^2 = 1 := by
    change ‖fullSpaceFockFourier B u.val‖^2 = 1
    rw [(fullSpaceFockFourier B).norm_map,hunit,one_pow]
  obtain ⟨G,hG,hD⟩ := exists_freeForm_electronSobolevGraph v
  obtain ⟨U,hU⟩ := exists_electronNumberGraph_lift v.val (uniformRootInput v).property
  have hUG := hU.trans hG.symm
  have hGcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    rw [hG]; exact hvcut
  have hUcut : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by rw [hU]; exact hvcut
  have hGunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1 := by rw [hG]; exact hvunit
  have hq := hsource α Λ h L ε hα hΛ hh hhΛ hL hε0 hε1 u hunit
    (physicalSectorWindow_of_cutoff (C₀*α^2) N hN u.val hcut) henergy
  let law := localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  let : IsProbabilityMeasure law := localizedCoherentFieldLaw_isProbability b L α hl ha N G hGcut hGunit
  have hiQ := localizedComplementNumberEnergy_integrable b L hl N U hUcut
  have hiE := localizedCoherentFieldLaw_pekarEnergy_integrable b L α hl ha N G hGcut
  have hiEx : Integrable (fun f : Spatial.OnePhonon => StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1) law :=
    hiE.sub (integrable_const _)
  have hs := localizedCoherentFieldLaw_orbital_stability b L α hl ha N G hGcut hGunit
  have hvar := coherent_physical_projected_energy_variational B Λ h L α _ hh hl ha b hb e N u G U hUG hG hGcut hq.1
  rw [hGunit,mul_one] at hvar
  have hEx : (∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1 ∂law) =
      (∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f ∂law)-StrongCoupling.Pekar.massEnergy 1 := by
    rw [integral_sub hiE (integrable_const _),integral_const,probReal_univ,one_smul]
  have ht : 0 ≤ (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (integral_nonneg (localizedComplementNumberEnergy_nonneg b L N U hUcut))
  have hτ := StrongCoupling.Pekar.global_field_stability.1
  have hEn : 0 ≤ ∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1 ∂law := by
    apply integral_nonneg
    intro f
    exact (mul_nonneg hτ.le (sq_nonneg _)).trans (StrongCoupling.Pekar.global_field_stability.2 f)
  have hbudget : (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y) +
      (∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1 ∂law) ≤
        ε+C*(L⁻¹^2+1/Real.sqrt Λ+L*h*Real.sqrt Λ) +
          (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*(α^2)⁻¹ := by
    rw [hEx]
    exact budget_of_projected_source _ _ _ _ _ _ _ hvar hq.2
  obtain ⟨hQ,hprox⟩ := retained_budget_consequences _ _ _ _ _ ht hEn hτ hbudget hs.2
  refine ⟨G,U,hG,hUG,inferInstance,hiQ,hiEx,hs.1,hbudget,hQ,hprox,?_⟩
  intro m hm
  exact localizedCoherentFieldLaw_moment_bound b L α C₀ hl ha m N hN G hGcut hGunit

end Spatial.Analysis

end
end
