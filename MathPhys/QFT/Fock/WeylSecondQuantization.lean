module

public import MathPhys.QFT.Fock.WeylSecondQuantizationBounded
public import MathPhys.QFT.Fock.SecondQuantizationCutoff
public import MathPhys.QFT.Fock.SupportCutoffLimit
public import MathPhys.QFT.Fock.WeylContinuity

/-!
# Weyl covariance of maximal additive observables

If `f` and `mf` belong to one-particle L², displacement preserves the
joint domain of `dΓ(m)` and `N¹ᐟ²`. The maximal graph transforms by
`dΓ(m)W(f)=W(f)(dΓ(m)+φ(mf)+⟪f,mf⟫)`.
The proof first restricts every particle to `|m|≤R`, uses bounded
coefficient covariance there, and passes to the limit in both graph
coordinates. This controls possible cancellations in total momentum.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace Fock

/-- The unbounded graph identity with a simultaneous all-particle support cutoff. -/
theorem weyl_secondQuantization_cutoff_graph (m : Momentum → ℝ) (hm : Measurable m)
    (f mf : OneParticleSpace) (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf)
    (u : NumberRoot) (v : Space) (hu : ((u : Space),v) ∈ (secondQuantization m hm).graph) (R : ℕ) :
    let s := observableSupport m R
    let hs := observableSupport_measurable m hm R
    let Q := MathPhys.L2.cutoff s hs
    let G := supportCutoff s hs
    (weyl (Q f) (G u),weyl (Q f)
      (G v + field (Q mf) (supportCutoffRoot s hs u) + ⟪Q f,Q mf⟫_ℂ • G u)) ∈
        (secondQuantization m hm).graph := by
  dsimp only
  let s := observableSupport m R
  let hs := observableSupport_measurable m hm R
  let Q : OneParticleSpace →L[ℂ] OneParticleSpace := MathPhys.L2.cutoff s hs
  let G := supportCutoff s hs
  have hG (w : Space) : G (G w) = G w :=
    congrArg (fun T : Space →L[ℂ] Space => T w) (supportCutoff_idempotent s hs)
  have he (k : Momentum) (hk : k ∈ s) : m k = observableCutoff m R k :=
    (observableCutoff_eq m R k hk).symm
  have hwu : G (weyl (Q f) (G u)) = weyl (Q f) (G u) := by
    have h := congrArg (fun T : Space →L[ℂ] Space => T (G u)) (supportCutoff_weyl s hs f)
    change G (weyl (Q f) (G u)) = weyl (Q f) (G (G u)) at h
    rwa [hG] at h
  apply (secondQuantization_graph_on_support s hs m (observableCutoff m R) hm
    (observableCutoff_measurable m hm R) he _ _ hwu).mpr
  have hg : (G u,G v) ∈ (secondQuantization m hm).graph :=
    supportCutoff_realMultiplier_graph s hs _ _ _ hu
  have hbounded := (secondQuantization_graph_on_support s hs m (observableCutoff m R) hm
    (observableCutoff_measurable m hm R) he (G u) (G v) (hG u)).mp hg
  exact weyl_secondQuantization_bounded_root_graph (observableCutoff m R)
    (observableCutoff_measurable m hm R) (Nat.cast_nonneg R) (observableCutoff_bound m R)
    (Q f) (Q mf) (observableCutoff_product m hm R f mf hf)
    (supportCutoffRoot s hs u) (G v) hbounded

/-- Exact Weyl covariance on the entire maximal joint observable and number-root domain. -/
theorem weyl_secondQuantization_graph (m : Momentum → ℝ) (hm : Measurable m)
    (f mf : OneParticleSpace) (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf)
    (u : NumberRoot) (v : Space) (hu : ((u : Space),v) ∈ (secondQuantization m hm).graph) :
    (weyl f (u : Space),weyl f (v + field mf u + ⟪f,mf⟫_ℂ • (u : Space))) ∈
      (secondQuantization m hm).graph := by
  let s := observableSupport m
  let hs := observableSupport_measurable m hm
  let Q (R : ℕ) : OneParticleSpace →L[ℂ] OneParticleSpace := MathPhys.L2.cutoff (s R) (hs R)
  let G (R : ℕ) := supportCutoff (s R) (hs R)
  have hex : ∀ᵐ k : Momentum ∂volume, ∀ᶠ R : ℕ in atTop, k ∈ s R :=
    Eventually.of_forall (observableSupport_exhausts m)
  have hQ (g : OneParticleSpace) : Tendsto (fun R => Q R g) atTop (𝓝 g) :=
    MathPhys.L2.cutoff_tendsto s hs hex g
  have hG (w : Space) : Tendsto (fun R => G R w) atTop (𝓝 w) :=
    supportCutoff_tendsto s hs hex w
  have hroot := supportCutoffRoot_coordinates_tendsto s hs hex u
  have hfield := field_tendsto (hQ mf) hroot
  have hinner : Tendsto (fun R => ⟪Q R f,Q R mf⟫_ℂ) atTop (𝓝 ⟪f,mf⟫_ℂ) :=
    (hQ f).inner (hQ mf)
  have hright := ((hG v).add hfield).add (hinner.smul (hG u))
  have hl := (weyl_joint_continuous.tendsto (f,(u : Space))).comp ((hQ f).prodMk_nhds (hG u))
  have hr := (weyl_joint_continuous.tendsto (f,v + field mf u + ⟪f,mf⟫_ℂ • (u : Space))).comp
    ((hQ f).prodMk_nhds hright)
  exact (secondQuantization_isSelfAdjoint m hm).isClosed.mem_of_tendsto
    (hl.prodMk_nhds hr) (Eventually.of_forall
      (weyl_secondQuantization_cutoff_graph m hm f mf hf u v hu))

/-- Coordinate momentum is a direct specialization of the maximal additive-observable identity. -/
theorem weyl_momentum_graph (j : Fin 3) (f mf : OneParticleSpace)
    (hf : (fun k => (k j : ℂ) * f k) =ᵐ[volume] mf)
    (u : NumberRoot) (v : Space) (hu : ((u : Space),v) ∈ (momentum j).graph) :
    (weyl f (u : Space),weyl f (v + field mf u + ⟪f,mf⟫_ℂ • (u : Space))) ∈ (momentum j).graph :=
  weyl_secondQuantization_graph _ _ f mf hf u v hu

end Fock
