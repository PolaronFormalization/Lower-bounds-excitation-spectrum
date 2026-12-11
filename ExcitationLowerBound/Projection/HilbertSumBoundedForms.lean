module
public import Mathlib.Analysis.Complex.OperatorNorm
public import StrongCoupling.Analysis.Riesz.Duality
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Sobolev.ChainRule
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Spectral.DiagonalTrace
public import StrongCoupling.Classical.Electron.EnergySpace
public import StrongCoupling.Classical.Electron.Gap
public import StrongCoupling.Classical.Electron.GroundState
public import StrongCoupling.Classical.Electron.Response
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Operator.Definition
public import StrongCoupling.Classical.Hessian.Operator.Potential
public import StrongCoupling.Classical.Hessian.Operator.RealFields
public import StrongCoupling.Classical.Hessian.Operator.SpatialFactor
public import StrongCoupling.Classical.Hessian.RealForms
public import StrongCoupling.Classical.Hessian.SquareRoot
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Spatial.Analysis.MixedForms

@[expose] public section

/-!
# Hilbert Sum Bounded Forms
-/

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

/-- Actual complex conjugation preserves the original weak H1 graph, with
conjugated weak derivatives. This is the proved smooth real chain rule. -/
theorem exists_sobolev_conjugate (g : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    ∃ v : StrongCoupling.Analysis.Sobolev.WeakSpace 1,
      v.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume]
        (fun x => star (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)) ∧
      ∀ j : Fin 3, v.val (StrongCoupling.Analysis.Sobolev.firstIndex j) =ᵐ[volume]
        (fun x => star (g.val (StrongCoupling.Analysis.Sobolev.firstIndex j) x)) := by
  have hd (z : ℂ) : fderiv ℝ (fun w : ℂ => star w) z=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := Complex.conjCLE.fderiv
  obtain ⟨v,hv,hvd⟩ := StrongCoupling.Analysis.Sobolev.exists_smoothComposition
    (fun z : ℂ => star z) Complex.conjCLE.contDiff (by simp) 1
    (fun z => by rw [hd,Complex.conjCLE_norm]; norm_num) g
  refine ⟨v,hv,?_⟩
  intro j
  filter_upwards [hvd j] with x hx
  rw [hd] at hx
  have hmap (w : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) w=star w := rfl
  exact hx.trans (hmap _)

/-- Conjugation on the existing weak graph; uniqueness follows from the
original zeroth-coordinate injection, so the choice introduces no new space. -/
def sobolevConjugate (g : StrongCoupling.Analysis.Sobolev.WeakSpace 1) : StrongCoupling.Analysis.Sobolev.WeakSpace 1 :=
  (exists_sobolev_conjugate g).choose

lemma sobolevConjugate_zeroth_ae (g : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    (sobolevConjugate g).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume]
      (fun x => star (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)) :=
  (exists_sobolev_conjugate g).choose_spec.1

lemma sobolevConjugate_first_ae (g : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) :
    (sobolevConjugate g).val (StrongCoupling.Analysis.Sobolev.firstIndex j) =ᵐ[volume]
      (fun x => star (g.val (StrongCoupling.Analysis.Sobolev.firstIndex j) x)) :=
  (exists_sobolev_conjugate g).choose_spec.2 j

lemma sobolevConjugate_zeroth (g : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    (sobolevConjugate g).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
      StrongCoupling.Analysis.Sobolev.l2Conjugation (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) :=
  Lp.ext ((sobolevConjugate_zeroth_ae g).trans (StrongCoupling.Analysis.Sobolev.l2Conjugation_ae _).symm)

lemma sobolevConjugate_first (g : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (j : Fin 3) :
    (sobolevConjugate g).val (StrongCoupling.Analysis.Sobolev.firstIndex j)=StrongCoupling.Analysis.Sobolev.l2Conjugation (g.val (StrongCoupling.Analysis.Sobolev.firstIndex j)) :=
  Lp.ext ((sobolevConjugate_first_ae g j).trans (StrongCoupling.Analysis.Sobolev.l2Conjugation_ae _).symm)

lemma sobolevConjugate_involutive : Function.Involutive sobolevConjugate := by
  intro g
  apply StrongCoupling.Analysis.Sobolev.weakSpace_zeroth_injective 1
  apply Lp.ext
  filter_upwards [sobolevConjugate_zeroth_ae (sobolevConjugate g),
    sobolevConjugate_zeroth_ae g] with x h1 h2
  rw [h1,h2,star_star]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma sobolevL2Conjugation_inner (f g : Spatial.OnePhonon) :
    ⟪StrongCoupling.Analysis.Sobolev.l2Conjugation f,StrongCoupling.Analysis.Sobolev.l2Conjugation g⟫_ℂ=star (⟪f,g⟫_ℂ) := by
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ∫ x, star (inner ℂ (f x) (g x)) := by
      apply integral_congr_ae
      filter_upwards [StrongCoupling.Analysis.Sobolev.l2Conjugation_ae f,StrongCoupling.Analysis.Sobolev.l2Conjugation_ae g] with x hf hg
      rw [hf,hg]
      simp [mul_comm]
    _ = _ := integral_conj

/-- The original electron potential is real and hence commutes with actual
L² conjugation, for every minimizer covered by the original form. -/
lemma pekarPotentialCLM_conjugation (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) hmass henergy (f : Spatial.OnePhonon) :
    StrongCoupling.Pekar.potentialCLM u hmass henergy (StrongCoupling.Analysis.Sobolev.l2Conjugation f)=
      StrongCoupling.Analysis.Sobolev.l2Conjugation (StrongCoupling.Pekar.potentialCLM u hmass henergy f) := by
  rw [StrongCoupling.Pekar.potentialCLM_apply,StrongCoupling.Pekar.potentialCLM_apply]
  apply Lp.ext
  filter_upwards [StrongCoupling.Pekar.potentialMul_ae u (StrongCoupling.Analysis.Sobolev.l2Conjugation f),
    StrongCoupling.Analysis.Sobolev.l2Conjugation_ae (StrongCoupling.Pekar.potentialMul u f),StrongCoupling.Pekar.potentialMul_ae u f,
    StrongCoupling.Analysis.Sobolev.l2Conjugation_ae f] with x h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  have hv : star (StrongCoupling.Pekar.eulerPotential u x)=StrongCoupling.Pekar.eulerPotential u x := by
    apply Complex.ext <;> simp [StrongCoupling.Pekar.eulerPotential_im]
  rw [star_mul,hv]
  exact mul_comm _ _

/-- Conjugation of the original electron form, with all weak derivatives
and original potential on their genuine domains. -/
theorem pekarElectronSesq_conjugation (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) hmass henergy
    (h k : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    StrongCoupling.Pekar.electronSesq u hmass henergy (sobolevConjugate h) (sobolevConjugate k)=
      star (StrongCoupling.Pekar.electronSesq u hmass henergy h k) := by
  have hg : ⟪StrongCoupling.Analysis.Riesz.gradientMap (sobolevConjugate h),
      StrongCoupling.Analysis.Riesz.gradientMap (sobolevConjugate k)⟫_ℂ=
      star (⟪StrongCoupling.Analysis.Riesz.gradientMap h,StrongCoupling.Analysis.Riesz.gradientMap k⟫_ℂ) := by
    simp only [PiLp.inner_apply,StrongCoupling.Analysis.Riesz.gradientMap_apply,sobolevConjugate_first,
      sobolevL2Conjugation_inner,star_sum]
  unfold StrongCoupling.Pekar.electronSesq
  rw [hg,sobolevConjugate_zeroth,sobolevConjugate_zeroth,
    pekarPotentialCLM_conjugation,sobolevL2Conjugation_inner,sobolevL2Conjugation_inner]
  simp only [star_sub,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

/-- The actual QH¹ domain is preserved when the original ground state is
real. No additional projection or spectral assumption is introduced. -/
theorem sobolevConjugate_mem_pekarElectronOrthogonal (u h : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hu : StrongCoupling.Analysis.Sobolev.l2Conjugation (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))=u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hh : h ∈ StrongCoupling.Pekar.electronOrthogonal u) : sobolevConjugate h ∈ StrongCoupling.Pekar.electronOrthogonal u := by
  apply (StrongCoupling.Pekar.mem_electronOrthogonal u _).mpr
  rw [sobolevConjugate_zeroth,←hu,sobolevL2Conjugation_inner]
  rw [(StrongCoupling.Pekar.mem_electronOrthogonal u h).mp hh,star_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

lemma pekarElectronSesq_sub_left (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) hmass henergy
    (h k z : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    StrongCoupling.Pekar.electronSesq u hmass henergy (h-k) z=
      StrongCoupling.Pekar.electronSesq u hmass henergy h z-StrongCoupling.Pekar.electronSesq u hmass henergy k z := by
  have hn := StrongCoupling.Pekar.electronSesq_smul_left u hmass henergy k z (-1:ℂ)
  simp only [neg_one_smul,star_neg,star_one,neg_one_mul] at hn
  rw [sub_eq_add_neg,StrongCoupling.Pekar.electronSesq_add_left,hn,sub_eq_add_neg]

lemma pekarElectronSesq_sub_right (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) hmass henergy
    (h k z : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    StrongCoupling.Pekar.electronSesq u hmass henergy h (k-z)=
      StrongCoupling.Pekar.electronSesq u hmass henergy h k-StrongCoupling.Pekar.electronSesq u hmass henergy h z := by
  rw [←StrongCoupling.Pekar.electronSesq_conj_symm u hmass henergy h (k-z),
    pekarElectronSesq_sub_left,star_sub,StrongCoupling.Pekar.electronSesq_conj_symm,StrongCoupling.Pekar.electronSesq_conj_symm]

/-- Uniqueness in the original orthogonal H1 energy domain follows from its
proved coercivity. It adds no invertibility or spectral premise. -/
theorem pekarReducedInverseH1_unique (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hmass : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2=1)
    (henergy : StrongCoupling.Pekar.electronEnergy u=StrongCoupling.Pekar.massEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x:ℂ)))
    (f : Spatial.OnePhonon) (z : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (hz : z ∈ StrongCoupling.Pekar.electronOrthogonal u)
    (hspec : ∀ x : StrongCoupling.Analysis.Sobolev.WeakSpace 1, x ∈ StrongCoupling.Pekar.electronOrthogonal u →
      StrongCoupling.Pekar.electronSesq u hmass henergy x z=⟪x.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),f⟫_ℂ) :
    z=StrongCoupling.Pekar.reducedInverseH1 u hmass henergy r hr hpos hu f := by
  let v := StrongCoupling.Pekar.reducedInverseH1 u hmass henergy r hr hpos hu f
  have hv : v ∈ StrongCoupling.Pekar.electronOrthogonal u := StrongCoupling.Pekar.reducedInverseH1_mem u hmass henergy r hr hpos hu f
  have hd := (StrongCoupling.Pekar.electronOrthogonal u).sub_mem hz hv
  have he : StrongCoupling.Pekar.electronSesq u hmass henergy (z-v) (z-v)=0 := by
    rw [pekarElectronSesq_sub_right,hspec (z-v) hd,
      StrongCoupling.Pekar.reducedInverseH1_spec u hmass henergy r hr hpos hu f (z-v) hd,sub_self]
  have hzero : StrongCoupling.Pekar.electronForm u (z-v)=0 := by
    rw [←StrongCoupling.Pekar.electronSesq_re_self u hmass henergy,he]
    rfl
  obtain ⟨c,C,hc,hC,hbounds⟩ := StrongCoupling.Pekar.exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  have hlow := (hbounds (z-v) ((StrongCoupling.Pekar.mem_electronOrthogonal u (z-v)).mp hd)).1
  rw [hzero] at hlow
  have hn : ‖z-v‖^2 ≤ 0 := (mul_le_mul_iff_right₀ hc).mp (by simpa only [mul_zero] using hlow)
  have hnorm : ‖z-v‖=0 := by nlinarith [norm_nonneg (z-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

lemma sobolevL2Conjugation_involutive : Function.Involutive StrongCoupling.Analysis.Sobolev.l2Conjugation := by
  intro f
  apply Lp.ext
  filter_upwards [StrongCoupling.Analysis.Sobolev.l2Conjugation_ae (StrongCoupling.Analysis.Sobolev.l2Conjugation f),StrongCoupling.Analysis.Sobolev.l2Conjugation_ae f] with x h1 h2
  rw [h1,h2,star_star]

lemma sobolevL2Conjugation_eq_self_of_real (f : Spatial.OnePhonon)
    (hf : ∀ᵐ x ∂volume, (f x).im=0) : StrongCoupling.Analysis.Sobolev.l2Conjugation f=f := by
  apply Lp.ext
  filter_upwards [StrongCoupling.Analysis.Sobolev.l2Conjugation_ae f,hf] with x hc hr
  rw [hc]
  apply Complex.ext <;> simp [hr]

/-- The original energy Riesz inverse commutes with conjugation because the
actual potential and ground state are real. Uniqueness is derived from the
proved electron form coercivity, never assumed as an analytic packet. -/
theorem pekarReducedInverseH1_conjugation (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hmass : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2=1)
    (henergy : StrongCoupling.Pekar.electronEnergy u=StrongCoupling.Pekar.massEnergy 1)
    (r : Spatial.EuclideanSpace3 → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x:ℂ)))
    (f : Spatial.OnePhonon) :
    sobolevConjugate (StrongCoupling.Pekar.reducedInverseH1 u hmass henergy r hr hpos hu f)=
      StrongCoupling.Pekar.reducedInverseH1 u hmass henergy r hr hpos hu (StrongCoupling.Analysis.Sobolev.l2Conjugation f) := by
  let z := StrongCoupling.Pekar.reducedInverseH1 u hmass henergy r hr hpos hu f
  have hground : StrongCoupling.Analysis.Sobolev.l2Conjugation (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))=u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    apply sobolevL2Conjugation_eq_self_of_real
    filter_upwards [hu] with x hx
    rw [hx]
    exact Complex.ofReal_im _
  have hz : z ∈ StrongCoupling.Pekar.electronOrthogonal u := StrongCoupling.Pekar.reducedInverseH1_mem u hmass henergy r hr hpos hu f
  apply pekarReducedInverseH1_unique u hmass henergy r hr hpos hu (StrongCoupling.Analysis.Sobolev.l2Conjugation f)
    (sobolevConjugate z) (sobolevConjugate_mem_pekarElectronOrthogonal u z hground hz)
  intro x hx
  have hcx := sobolevConjugate_mem_pekarElectronOrthogonal u x hground hx
  have hs := StrongCoupling.Pekar.reducedInverseH1_spec u hmass henergy r hr hpos hu f (sobolevConjugate x) hcx
  have he := pekarElectronSesq_conjugation u hmass henergy (sobolevConjugate x) z
  rw [sobolevConjugate_involutive x] at he
  rw [he,hs]
  have hi := sobolevL2Conjugation_inner (x.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (StrongCoupling.Analysis.Sobolev.l2Conjugation f)
  rw [sobolevL2Conjugation_involutive f,←sobolevConjugate_zeroth x] at hi
  rw [hi,star_star]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
local notation "F" => Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)

/-- Literal real forcing from the original real Pekar profile and I1. -/
lemma pekarChosenHessianForcing_real (η : F) :
    ∀ᵐ x ∂volume, (StrongCoupling.Pekar.hessianForcing η x).im=0 := by
  let p := StrongCoupling.Pekar.hessianRieszProduct StrongCoupling.Pekar.centeredRepresentative StrongCoupling.Pekar.centeredRepresentative_memLp_three
    (StrongCoupling.Pekar.hessianRealFieldInclusion η)
  have hf : StrongCoupling.Pekar.hessianForcing η=(-2:ℂ) • p := rfl
  rw [hf]
  filter_upwards [Lp.coeFn_smul (-2:ℂ) p,
    StrongCoupling.Pekar.hessianRieszProduct_ae StrongCoupling.Pekar.centeredRepresentative StrongCoupling.Pekar.centeredRepresentative_memLp_three
      (StrongCoupling.Pekar.hessianRealFieldInclusion η),StrongCoupling.Pekar.sobolevOperator_realField_im_ae η] with x hs hp hi
  change p x=StrongCoupling.Pekar.centeredRepresentative x*StrongCoupling.Analysis.Riesz.sobolevOperator (StrongCoupling.Pekar.hessianRealFieldInclusion η) x at hp
  rw [hs,Pi.smul_apply,hp]
  simp [smul_eq_mul,Complex.mul_im,StrongCoupling.Pekar.centeredRepresentative_im,hi]

lemma pekarChosenElectronResponse_conjugation (η : F) :
    sobolevConjugate (StrongCoupling.Pekar.electronResponse η)=StrongCoupling.Pekar.electronResponse η := by
  have h := pekarReducedInverseH1_conjugation StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae (StrongCoupling.Pekar.hessianForcing η)
  rw [sobolevL2Conjugation_eq_self_of_real _ (pekarChosenHessianForcing_real η)] at h
  exact h

/-- The original response, now with its proved reality in all original weak
coordinates. This does not replace the response by a real part. -/
def pekarChosenElectronRealResponse (η : F) : StrongCoupling.Analysis.Sobolev.RealWeakSpace 1 :=
  ⟨(StrongCoupling.Pekar.electronResponse η).val,by
    apply (StrongCoupling.Analysis.Sobolev.mem_realWeakGraph_iff _).mpr
    refine ⟨(StrongCoupling.Pekar.electronResponse η).property,?_⟩
    intro β
    obtain ⟨o,rfl⟩ := StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv.surjective β
    cases o with
    | none =>
      exact (sobolevConjugate_zeroth _).symm.trans
        (congrArg (fun z : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => z.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
          (pekarChosenElectronResponse_conjugation η))
    | some j =>
      exact (sobolevConjugate_first _ j).symm.trans
        (congrArg (fun z : StrongCoupling.Analysis.Sobolev.WeakSpace 1 => z.val (StrongCoupling.Analysis.Sobolev.firstIndex j))
          (pekarChosenElectronResponse_conjugation η))⟩

@[simp] lemma pekarChosenElectronRealResponse_toComplex (η : F) :
    StrongCoupling.Analysis.Sobolev.RealWeakSpace.toComplex (pekarChosenElectronRealResponse η)=StrongCoupling.Pekar.electronResponse η := rfl

/-- The full COMPLEX energy Gram identity, not only its real part. -/
theorem pekarChosenElectronResponse_complex_gram (η ζ : F) :
    StrongCoupling.Pekar.electronSesq StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy
      (StrongCoupling.Pekar.electronResponse η) (StrongCoupling.Pekar.electronResponse ζ)=
      ((inner ℝ η (StrongCoupling.Pekar.responseOperator ζ):ℝ):ℂ) := by
  apply Complex.ext
  · exact (StrongCoupling.Pekar.responseOperator_gram η ζ).symm
  · simpa only [pekarChosenElectronRealResponse_toComplex,Complex.ofReal_im] using
      StrongCoupling.Pekar.electronSesq_real (pekarChosenElectronRealResponse η) (pekarChosenElectronRealResponse ζ)

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
variable {J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Componentwise amplification in the existing Hilbert sum, for an
arbitrary residual basis index (no countability or separability assumption). -/
def hilbertSumMap (A : E →L[ℂ] F) : lp (fun _ : J => E) 2 →L[ℂ] lp (fun _ : J => F) 2 :=
  lp.mapCLM 2 (fun _ => A) (norm_nonneg A) (fun _ => le_rfl)

@[simp] lemma hilbertSumMap_apply (A : E →L[ℂ] F) (U : lp (fun _ : J => E) 2) (j : J) :
    hilbertSumMap A U j=A (U j) := rfl

/-- The existing form is amplified by its Riesz operator on the original
Hilbert sum, rather than by a new completion or an assumed tensor form. -/
def hilbertSumBoundedForm (B : BoundedForm E) : BoundedForm (lp (fun _ : J => E) 2) :=
  (InnerProductSpace.toDual ℂ (lp (fun _ : J => E) 2)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (hilbertSumMap (InnerProductSpace.continuousLinearMapOfBilin B))

/-- Exact absolutely convergent component series. -/
theorem hilbertSumBoundedForm_hasSum (B : BoundedForm E) (U V : lp (fun _ : J => E) 2) :
    HasSum (fun j => B (U j) (V j)) (hilbertSumBoundedForm B U V) := by
  change HasSum (fun j => B (U j) (V j))
    (inner ℂ (hilbertSumMap (InnerProductSpace.continuousLinearMapOfBilin B) U) V)
  have h := lp.hasSum_inner (𝕜 := ℂ) (hilbertSumMap (InnerProductSpace.continuousLinearMapOfBilin B) U) V
  simpa only [hilbertSumMap_apply,InnerProductSpace.continuousLinearMapOfBilin_apply] using h

theorem hilbertSumBoundedForm_summable_norm (B : BoundedForm E) (U V : lp (fun _ : J => E) 2) :
    Summable (fun j => ‖B (U j) (V j)‖) :=
  (hilbertSumBoundedForm_hasSum B U V).summable.norm

/-- Exact number/ambient norm series for every lifted graph map. -/
theorem hilbertSumMap_norm_sq_hasSum (A : E →L[ℂ] F) (U : lp (fun _ : J => E) 2) :
    HasSum (fun j => ‖A (U j)‖^2) (‖hilbertSumMap A U‖^2) := by
  simpa only [hilbertSumMap_apply,ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (hilbertSumMap A U)

end Spatial.Analysis

end
end
