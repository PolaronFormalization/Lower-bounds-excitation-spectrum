module

public import StrongCoupling.Analysis.FourierDilation
public import StrongCoupling.Hamiltonian.Full
public import StrongCoupling.Hamiltonian.Fiber
public import MathPhys.QFT.ParticleField.LLPMap

/-!
# Lee–Low–Pines decomposition in strong-coupling units

The position gauge is unchanged by the joint dilation. The Fourier transform
inverts the electron length scale and leaves the phonon dilation intact.
This identifies the graph of the full scaled Hamiltonian with the graphs of
the scaled fibers under the original Lee–Low–Pines transform.
-/

@[expose] public section

noncomputable section

open MeasureTheory MathPhys ParticleField

namespace StrongCoupling.Hamiltonian

theorem llp_parity (u : Space) : llp (parity u) = parity (llp u) := by
  rw [parity_eq_compLp, parity_eq_compLp]
  apply llp_map
  intro x v
  change Fock.translation x (Fock.parity v) = Fock.parity (Fock.translation x v)
  apply lp.ext
  funext n
  rw [Fock.translation_apply, Fock.parity_apply, Fock.parity_apply,
    Fock.translation_apply, map_smul]

theorem llp_signedUnitary_ae (g : ℝ) (u : Space) :
    llp (Froehlich.Signed.Full.Position.unitary g u) =ᵐ[volume]
      fun P => Froehlich.Signed.Fiber.unitary g (llp u P) := by
  unfold Froehlich.Signed.Full.Position.unitary Froehlich.Signed.Fiber.unitary
  by_cases hg : 0 ≤ g
  · simp only [ite_eq_left hg]
    exact Filter.EventuallyEq.rfl
  · simp only [ite_eq_right hg, llp_parity]
    exact parity_ae (llp u)

/-- Signed full and fiber operators obey the same decomposition as the canonical ones. -/
theorem signed_full_graph_iff (g : ℝ) (u v : Space) :
    (u, v) ∈ (Froehlich.Signed.Full.Position.hamiltonian g).graph ↔
      ∀ᵐ P ∂volume, (llp u P, llp v P) ∈ (Froehlich.Signed.Fiber.hamiltonian g P).graph := by
  rw [Froehlich.Signed.Full.Position.hamiltonian_graph_unitary,
    Froehlich.Full.Position.hamiltonian_graph_iff]
  apply Filter.eventually_congr
  filter_upwards [llp_signedUnitary_ae g u, llp_signedUnitary_ae g v] with P hu hv
  rw [hu, hv, Froehlich.Signed.Fiber.hamiltonian_graph_unitary]

variable (α : ℝ) (hα : 0 < α)

theorem translation_dilation (x : Fock.Momentum) (u : Fock.Space) :
    Fock.translation x (Fock.dilation α hα u) =
      Fock.dilation α hα (Fock.translation (α⁻¹ • x) u) := by
  apply lp.ext
  funext n
  rw [Fock.translation_apply, Fock.dilation_apply, Fock.dilation_apply, Fock.translation_apply]
  apply (Fock.sectorEmbedding n).injective
  apply Lp.ext
  filter_upwards [Fock.translationSector_ae x n (Fock.sectorDilation α hα n (u n)),
    Fock.sectorDilation_ae α hα n (u n), Fock.sectorDilation_ae α hα n
      (Fock.translationSector (α⁻¹ • x) n (u n)), (Fock.dilation_quasiMeasurePreserving hα n).ae
      (Fock.translationSector_ae (α⁻¹ • x) n (u n))] with k ht hd hdt htd
  have phase : Fock.translationPhase (α⁻¹ • x) n (α • k) = Fock.translationPhase x n k := by
    have hs : Fock.sectorMomentum n (α • k) = α • Fock.sectorMomentum n k :=
      sectorMomentum_smul α n k
    rw [Fock.translationPhase, Fock.translationPhase, hs, real_inner_smul_left,
      real_inner_smul_right, inv_mul_cancel_left₀ hα.ne']
  rw [← ht, hd, hdt, ← htd, phase, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem gauge_fullDilation (u : Space) :
    gauge (fullDilation α hα u) = fullDilation α hα (gauge u) := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Fock.Momentum)
    (inv_ne_zero hα.ne')
  filter_upwards [gauge_ae (fullDilation α hα u), fullDilation_ae α hα u,
    fullDilation_ae α hα (gauge u), hq.ae (gauge_ae u)] with x hg hd hdg hgd
  rw [hg, hd, hdg, hgd, map_smul, translation_dilation]

/-- In the total momentum representation both momenta scale in the same direction. -/
def totalMomentumDilation : Space ≃ₗᵢ[ℂ] Space :=
  (L2.dilation α⁻¹ (inv_pos.mpr hα)).trans (pointwiseDilation α hα)

theorem totalMomentumDilation_ae (u : Space) :
    totalMomentumDilation α hα u =ᵐ[volume] fun P =>
      ((α * Real.sqrt α : ℝ) : ℂ) • Fock.dilation α hα (u (α • P)) := by
  change pointwiseDilation α hα (L2.dilation α⁻¹ (inv_pos.mpr hα) u) =ᵐ[volume] _
  filter_upwards [pointwiseDilation_ae α hα (L2.dilation α⁻¹ (inv_pos.mpr hα) u),
    L2.dilation_ae α⁻¹ (inv_pos.mpr hα) u] with P hp hd
  rw [hp, hd, map_smul, dilationAmplitude_inv hα, inv_inv]

theorem pointwiseDilation_eq_compLp (u : Space) :
    pointwiseDilation α hα u =
      (Fock.dilation α hα).toLinearIsometry.toContinuousLinearMap.compLp u := by
  apply Lp.ext
  filter_upwards [pointwiseDilation_ae α hα u,
    (Fock.dilation α hα).toLinearIsometry.toContinuousLinearMap.coeFn_compLp u] with x hd hc
  rw [hd, hc]
  rfl

theorem llp_fullDilation (u : Space) :
    llp (fullDilation α hα u) = totalMomentumDilation α hα (llp u) := by
  rw [llp_apply, gauge_fullDilation, llp_apply, fullDilation, totalMomentumDilation,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    pointwiseDilation_eq_compLp, pointwiseDilation_eq_compLp, L2.physicalFourier_map,
    physicalFourier_dilation]

theorem fiber_graph_iff (P : Fock.Momentum) (x y : Fock.Space) :
    (x, y) ∈ (fiber α hα P).graph ↔
      ((Fock.dilation α hα).symm x, ((α ^ 2 : ℝ) : ℂ) • (Fock.dilation α hα).symm y) ∈
        (Froehlich.Signed.Fiber.hamiltonian (signedCoupling α) (α • P)).graph := by
  rw [fiber, scaled_graph_iff _ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
  simp only [Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, inv_inv]

include hα in
theorem ae_momentum_smul_iff (p : Fock.Momentum → Prop) :
    (∀ᵐ P ∂volume, p (α • P)) ↔ ∀ᵐ P ∂volume, p P := by
  constructor
  · intro hp
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Fock.Momentum)
      (inv_ne_zero hα.ne')
    filter_upwards [hq.ae hp] with P hP
    rwa [smul_inv_smul₀ hα.ne'] at hP
  · exact (Measure.quasiMeasurePreserving_smul (volume : Measure Fock.Momentum) hα.ne').ae

/-- The full graph is exactly the almost-everywhere family of scaled fiber graphs. -/
theorem full_graph_iff_fiber (u v : Space) :
    (u, v) ∈ (full α hα).graph ↔
      ∀ᵐ P ∂volume, (llp u P, llp v P) ∈ (fiber α hα P).graph := by
  obtain ⟨u, rfl⟩ := (fullDilation α hα).surjective u
  obtain ⟨v, rfl⟩ := (fullDilation α hα).surjective v
  rw [full_graph_iff, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    signed_full_graph_iff, map_smul, ← ae_momentum_smul_iff α hα,
    llp_fullDilation, llp_fullDilation]
  apply Filter.eventually_congr
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Fock.Momentum) hα.ne'
  have hc : ((α * Real.sqrt α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  filter_upwards [totalMomentumDilation_ae α hα (llp u), totalMomentumDilation_ae α hα (llp v),
    hq.ae (Lp.coeFn_smul ((α ^ 2 : ℝ) : ℂ) (llp v))] with P hu hv hs
  rw [hu, hv, hs, Pi.smul_apply]
  change _ ↔ ((α * Real.sqrt α : ℝ) : ℂ) •
    (Fock.dilation α hα (llp u (α • P)), Fock.dilation α hα (llp v (α • P))) ∈
      (fiber α hα P).graph
  rw [Submodule.smul_mem_iff _ hc, fiber_graph_iff,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The fiber outputs must admit a single square-integrable representative. -/
theorem full_domain_iff_fiber (u : Space) :
    u ∈ (full α hα).domain ↔
      ∃ v : Space, ∀ᵐ P ∂volume, (llp u P, v P) ∈ (fiber α hα P).graph := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨llp v, (full_graph_iff_fiber α hα u v).mp hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨llp.symm v, (full_graph_iff_fiber α hα u _).mpr ?_⟩
    rwa [LinearIsometryEquiv.apply_symm_apply]

theorem full_action_ae (u : (full α hα).domain) :
    ∀ᵐ P ∂volume, (llp (u : Space) P, llp (full α hα u) P) ∈ (fiber α hα P).graph :=
  (full_graph_iff_fiber α hα _ _).mp ((full α hα).mem_graph u)

end StrongCoupling.Hamiltonian
