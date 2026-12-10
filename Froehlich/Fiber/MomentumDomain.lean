module

public import Froehlich.Fiber.EnergyDomain
public import Froehlich.Fiber.EnergyIdentity
public import MathPhys.QFT.Fock.SecondQuantization

/-!
# The fiber form domain as a joint momentum domain

The physical fiber energy domain is exactly the intersection of the
square-root number domain and the three maximal field-momentum domains.
The normalized kinetic maps are identified with the actual momentum
graphs. A bounded reconstruction formula recovers energy coordinates
from the physical vector, its number action, and its shifted momenta.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Froehlich.Fiber

/-- The energy-domain kinetic action belongs to the actual maximal momentum graph. -/
theorem kinetic_momentum_graph (P : Fock.Momentum) (j : Fin 3) (u : EnergySpace P) :
    (energyEmbedding P u, kinetic P j u + (P j : ℂ) • energyEmbedding P u) ∈
      (Fock.momentum j).graph := by
  rw [Fock.momentum_graph_iff]
  intro n
  have ha := Lp.coeFn_add (Fock.sectorEmbedding n (kinetic P j u n))
    ((P j : ℂ) • Fock.sectorEmbedding n (energyEmbedding P u n))
  have hs := Lp.coeFn_smul (P j : ℂ) (Fock.sectorEmbedding n (energyEmbedding P u n))
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  filter_upwards [kinetic_ae P j u n, ha, hs] with k hk ha hs
  simp only [Pi.add_apply, Pi.smul_apply] at ha hs
  rw [ha, hs, ← hk]
  simp only [kineticSymbol, Complex.ofReal_sub, smul_eq_mul]
  ring

theorem energyEmbedding_mem_momentum (P : Fock.Momentum) (j : Fin 3) (u : EnergySpace P) :
    energyEmbedding P u ∈ (Fock.momentum j).domain :=
  (Fock.momentum j).mem_domain_of_mem_graph (kinetic_momentum_graph P j u)

theorem kinetic_coordinates_ae (P : Fock.Momentum) (j : Fin 3) (u : Fock.Space) (n : ℕ) :
    (fun k => (kineticRatio P j n k : ℂ) • Fock.sectorEmbedding n (u n) k)
      =ᵐ[Fock.sectorMeasure n]
        Fock.sectorEmbedding n (kinetic P j ((energyCoordinates P).symm u) n) :=
  Fock.sectorMultiplier_ae n _ _ _ _ (u n)

theorem numberAction_coordinates_ae (P : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    (fun k => (numberRatio P n k : ℂ) • Fock.sectorEmbedding n (u n) k)
      =ᵐ[Fock.sectorMeasure n]
        Fock.sectorEmbedding n (numberAction P ((energyCoordinates P).symm u) n) :=
  Fock.sectorMultiplier_ae n _ _ _ _ (u n)

theorem energyWeight_reconstruction (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    (energyWeight P n k)⁻¹ + numberRatio P n k * Real.sqrt n +
      (∑ j : Fin 3, kineticRatio P j n k * kineticSymbol P j n k) = energyWeight P n k := by
  have hn : energyWeight P n k ≠ 0 :=
    (zero_lt_one.trans_le (one_le_energyWeight P n k)).ne'
  have he : (∑ j : Fin 3, kineticSymbol P j n k ^ 2) =
      ‖Fock.sectorMomentum n k - P‖ ^ 2 := by
    simpa only [kineticSymbol, PiLp.sub_apply] using
      (EuclideanSpace.real_norm_sq_eq (Fock.sectorMomentum n k - P)).symm
  have hm : (∑ j : Fin 3, kineticRatio P j n k * kineticSymbol P j n k) =
      (∑ j : Fin 3, kineticSymbol P j n k ^ 2) / energyWeight P n k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold kineticRatio
    ring
  rw [hm, he, numberRatio]
  apply (mul_left_injective₀ hn)
  field_simp
  have hw := energyWeight_sq P n k
  unfold freeSymbol at hw
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

/-- Recover normalized energy coordinates from a vector and its physical first-order actions. -/
def energyReconstruction (P : Fock.Momentum) (u z : Fock.Space) (v : Fin 3 → Fock.Space) :
    EnergySpace P :=
  (energyCoordinates P).symm
    (energyEmbedding P ((energyCoordinates P).symm u) +
      numberAction P ((energyCoordinates P).symm z) +
      ∑ j : Fin 3, kinetic P j ((energyCoordinates P).symm (v j)))

private theorem reconstruction_weighted_ae (P : Fock.Momentum) (u z : Fock.Space)
    (v : Fin 3 → Fock.Space)
    (hz : ∀ n, z n = (Real.sqrt n : ℂ) • u n)
    (hv : ∀ j n, (fun k => (kineticSymbol P j n k : ℂ) •
      Fock.sectorEmbedding n (u n) k) =ᵐ[Fock.sectorMeasure n]
        Fock.sectorEmbedding n (v j n)) (n : ℕ) :
    (fun k => (energyWeight P n k : ℂ) • Fock.sectorEmbedding n (u n) k)
      =ᵐ[Fock.sectorMeasure n]
        Fock.sectorEmbedding n (energyCoordinates P (energyReconstruction P u z v) n) := by
  let a := Fock.sectorEmbedding n (energyEmbedding P ((energyCoordinates P).symm u) n)
  let b := Fock.sectorEmbedding n (numberAction P ((energyCoordinates P).symm z) n)
  let c (j : Fin 3) := Fock.sectorEmbedding n
    (kinetic P j ((energyCoordinates P).symm (v j)) n)
  have he : Fock.sectorEmbedding n (energyCoordinates P (energyReconstruction P u z v) n) =
      a + b + ∑ j : Fin 3, c j := by
    simp only [energyReconstruction, LinearIsometryEquiv.apply_symm_apply,
      lp.coeFn_add, lp.coeFn_sum, Pi.add_apply, Finset.sum_apply, map_add, map_sum]
    rfl
  rw [he]
  have hz' : Fock.sectorEmbedding n (z n) =ᵐ[Fock.sectorMeasure n]
      fun k => (Real.sqrt n : ℂ) • Fock.sectorEmbedding n (u n) k := by
    rw [hz n, map_smul]
    exact Lp.coeFn_smul _ _
  have hk : ∀ᵐ k ∂Fock.sectorMeasure n, ∀ j : Fin 3,
      (kineticRatio P j n k : ℂ) • Fock.sectorEmbedding n (v j n) k = c j k :=
    ae_all_iff.mpr (fun j => kinetic_coordinates_ae P j (v j) n)
  have hv' : ∀ᵐ k ∂Fock.sectorMeasure n, ∀ j : Fin 3,
      (kineticSymbol P j n k : ℂ) • Fock.sectorEmbedding n (u n) k =
        Fock.sectorEmbedding n (v j n) k := ae_all_iff.mpr (fun j => hv j n)
  have ha := sectorEnergyEmbedding_ae P n (u n)
  change (fun k => reciprocalWeight P n k • Fock.sectorEmbedding n (u n) k)
    =ᵐ[Fock.sectorMeasure n] a at ha
  filter_upwards [ha, numberAction_coordinates_ae P z n, hz', hk, hv',
    Lp.coeFn_add (a + b) (∑ j, c j), Lp.coeFn_add a b,
    Lp.coeFn_fun_finsetSum Finset.univ c] with k ha hb hz hk hv hadd hab hsum
  simp only [Pi.add_apply] at hadd hab
  rw [hadd, hab, hsum, ← ha, ← hb, hz]
  have hc : (∑ j : Fin 3, c j k) =
      (∑ j : Fin 3, (kineticRatio P j n k : ℂ) * (kineticSymbol P j n k : ℂ)) •
        Fock.sectorEmbedding n (u n) k := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hk j, ← hv j, smul_smul]
  rw [hc, smul_smul, ← add_smul, ← add_smul]
  congr 1
  have hr := congrArg (fun r : ℝ => (r : ℂ)) (energyWeight_reconstruction P n k)
  simpa only [reciprocalWeight, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sum] using hr.symm

/-- The reconstruction recovers exactly the vector specified by its number and momentum graphs. -/
theorem energyEmbedding_reconstruction (P : Fock.Momentum) (u z : Fock.Space)
    (v : Fin 3 → Fock.Space) (hz : (u, z) ∈ (Fock.numberPower (1 / 2)).graph)
    (hv : ∀ j, (u, v j + (P j : ℂ) • u) ∈ (Fock.momentum j).graph) :
    energyEmbedding P (energyReconstruction P u z v) = u := by
  have hn : ∀ n, z n = (Real.sqrt n : ℂ) • u n := by
    obtain ⟨x, hx, hz⟩ := (Fock.numberPower (1 / 2)).mem_graph_iff.mp hz
    change (x : Fock.Space) = u at hx
    change Fock.numberPower (1 / 2) x = z at hz
    intro n
    rw [← hz, Fock.numberRoot_apply, hx]
  have hm (j : Fin 3) (n : ℕ) :
      (fun k => (kineticSymbol P j n k : ℂ) • Fock.sectorEmbedding n (u n) k)
        =ᵐ[Fock.sectorMeasure n] Fock.sectorEmbedding n (v j n) := by
    have h := (Fock.momentum_graph_iff j _ _).mp (hv j) n
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, map_add, map_smul] at h
    filter_upwards [h, Lp.coeFn_add (Fock.sectorEmbedding n (v j n))
      ((P j : ℂ) • Fock.sectorEmbedding n (u n)),
      Lp.coeFn_smul (P j : ℂ) (Fock.sectorEmbedding n (u n))] with k h ha hs
    simp only [Pi.add_apply, Pi.smul_apply] at ha hs
    rw [ha, hs] at h
    simp only [kineticSymbol, Complex.ofReal_sub, sub_smul]
    exact sub_eq_of_eq_add h
  apply lp.ext
  funext n
  apply (Fock.sectorEmbedding n).injective
  apply Lp.ext
  filter_upwards [energyEmbedding_weighted_ae P (energyReconstruction P u z v) n,
    reconstruction_weighted_ae P u z v hn hm n] with k he hr
  have hw : (energyWeight P n k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (one_le_energyWeight P n k)).ne'
  exact (smul_right_injective _ hw) (he.trans hr.symm)

/-- The free form domain is the joint maximal number-root and field-momentum domain. -/
theorem energyDomain_iff_momentum (P : Fock.Momentum) (u : Fock.Space) :
    u ∈ energyDomain P ↔ u ∈ (Fock.numberPower (1 / 2)).domain ∧
      ∀ j : Fin 3, u ∈ (Fock.momentum j).domain := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨energyEmbedding_mem_numberRoot P x, fun j => energyEmbedding_mem_momentum P j x⟩
  · rintro ⟨hn, hm⟩
    let z := Fock.numberPower (1 / 2) ⟨u, hn⟩
    let v (j : Fin 3) := Fock.momentum j ⟨u, hm j⟩ - (P j : ℂ) • u
    refine ⟨energyReconstruction P u z v, energyEmbedding_reconstruction P u z v
      ((Fock.numberPower (1 / 2)).mem_graph ⟨u, hn⟩) ?_⟩
    intro j
    dsimp only [v]
    rw [sub_add_cancel]
    exact (Fock.momentum j).mem_graph ⟨u, hm j⟩

/-- Changing the total momentum changes the energy norm, but not its physical domain. -/
theorem energyDomain_eq (P Q : Fock.Momentum) : energyDomain P = energyDomain Q := by
  ext u
  rw [energyDomain_iff_momentum, energyDomain_iff_momentum]

theorem energyReconstruction_actions (P : Fock.Momentum) (u : EnergySpace P) :
    energyReconstruction P (energyEmbedding P u) (numberAction P u) (fun j => kinetic P j u) = u := by
  apply energyEmbedding_injective P
  apply energyEmbedding_reconstruction
  · rw [← numberInput_action]
    exact (Fock.numberPower (1 / 2)).mem_graph (numberInput P u)
  · exact fun j => kinetic_momentum_graph P j u

/-- The reconstruction is bounded even before its inputs satisfy the graph conditions. -/
theorem energyReconstruction_norm_le (P : Fock.Momentum) (u z : Fock.Space)
    (v : Fin 3 → Fock.Space) :
    ‖energyReconstruction P u z v‖ ≤ ‖u‖ + ‖z‖ + ∑ j : Fin 3, ‖v j‖ := by
  have hn : ‖numberAction P ((energyCoordinates P).symm z)‖ ≤ ‖z‖ := by
    change ‖lp.diagonalMap (numberSector P) zero_le_one (numberSector_norm P) z‖ ≤ ‖z‖
    simpa only [one_mul] using
      lp.diagonalMap_norm_le (numberSector P) zero_le_one (numberSector_norm P) z
  have hk (j : Fin 3) : ‖kinetic P j ((energyCoordinates P).symm (v j))‖ ≤ ‖v j‖ := by
    change ‖lp.diagonalMap (kineticSector P j) zero_le_one (kineticSector_norm P j) (v j)‖ ≤ ‖v j‖
    simpa only [one_mul] using
      lp.diagonalMap_norm_le (kineticSector P j) zero_le_one (kineticSector_norm P j) (v j)
  have he : ‖energyEmbedding P ((energyCoordinates P).symm u)‖ ≤ ‖u‖ :=
    (energyEmbedding_norm_le P _).trans_eq ((energyCoordinates P).symm.norm_map u)
  rw [energyReconstruction, LinearIsometryEquiv.norm_map]
  calc
    _ ≤ (‖energyEmbedding P ((energyCoordinates P).symm u)‖ +
        ‖numberAction P ((energyCoordinates P).symm z)‖) +
        ‖∑ j : Fin 3, kinetic P j ((energyCoordinates P).symm (v j))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖u‖ + ‖z‖ + ∑ j : Fin 3, ‖v j‖ :=
      add_le_add (add_le_add he hn)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hk j)))

end Froehlich.Fiber
