import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Ground.Preparation.NumberCutoffFormLift
import StrongCoupling.Spatial.Fock.Amplification

/-!
# Bochner Weyl Cutoff Number Graphs
-/

section

noncomputable section
open scoped InnerProductSpace ENNReal
namespace Spatial.Bosons
open Spatial.Analysis

/-- The original maximal strong number input of an actual particle cutoff. -/
def numberCutoffStrongInput (N : ℕ) (u : BosonicFockSpace) : numberOperator.domain :=
  ⟨cutoff Sector N u,scalarDiagonal_cutoff_mem Sector (fun n => (n:ℝ)) N u⟩

theorem numberCutoffStrongInput_val (N : ℕ) (u : BosonicFockSpace) :
    (numberCutoffStrongInput N u).val=cutoff Sector N u := rfl

/-- Sharp unshifted number-half cutoff norm: sqrt N, without an extra one. -/
theorem numberHalfMap_numberCutoffFormLift_bound (N : ℕ) (u : BosonicFockSpace) :
    ‖numberHalfMap (numberCutoffFormLift N u)‖ ≤ Real.sqrt (N:ℝ)*‖u‖ := by
  let v := numberHalfWeightedInput (numberCutoffFormLift N u)
  have hv : v.val=cutoff Sector N u := numberCutoffFormLift_embedding N u
  have h : ‖numberPower Sector (1/2) v‖ ≤ ‖(Real.sqrt (N:ℝ):ℂ) • u‖ := by
    apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
    intro n
    rw [numberPower_apply Sector (1/2) (by norm_num),hv,cutoff_apply]
    change ‖(((n:ℝ)^(1/2:ℝ):ℝ):ℂ) • (if n ≤ N then u n else 0)‖ ≤
      ‖(Real.sqrt (N:ℝ):ℂ) • u n‖
    by_cases hn : n ≤ N
    · rw [ite_eq_left hn]
      simp only [norm_smul,Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1/2:ℝ)),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg (u n))
      rw [←Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hn)
    · rw [ite_eq_right hn,smul_zero,norm_zero]
      exact norm_nonneg _
  change ‖numberPower Sector (1/2) v‖ ≤ _
  simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h

/-- The original number square-root pairing on strong number inputs.
Both series are absolutely convergent native Hilbert inner products. -/
theorem number_half_pairing_on_number (u v : numberOperator.domain) :
    inner ℂ (numberPower Sector (1/2) (numberConjugationHalfInput u))
      (numberPower Sector (1/2) (numberConjugationHalfInput v))=
      inner ℂ u.val (numberOperator v) := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [numberPower_apply Sector (1/2) (by norm_num),numberPower_apply Sector (1/2) (by norm_num),numberDiagonal_apply]
  let s : ℝ := (n:ℝ)^(1/2:ℝ)
  change inner ℂ ((s:ℂ) • u.val n)
    ((s:ℂ) • v.val n)=inner ℂ (u.val n) ((n:ℂ) • v.val n)
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  have hr : s^2=(n:ℝ) := by
    dsimp only [s]
    rw [←Real.sqrt_eq_rpow,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hc : (s:ℂ)^2=(n:ℂ) := by exact_mod_cast hr
  calc
    _ = (s:ℂ)^2*inner ℂ (u.val n) (v.val n) := by ring
    _ = _ := by rw [hc]

end Spatial.Bosons

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
open Spatial.Analysis

/-- The actual unscaled N^(1/2) W(f) E_N map on the original Fock space. -/
def cutoffWeylNumberRoot (f : OneBoson) (N : ℕ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  (numberHalfExtended f).comp (numberCutoffFormLift N)

/-- Bounded Gram compression of the original conjugated number. The exact
E_N W(f)^* N W(f) E_N action is proved below on every original vector. -/
def cutoffWeylNumberCompression (f : OneBoson) (N : ℕ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  (cutoffWeylNumberRoot f N).adjoint.comp (cutoffWeylNumberRoot f N)

theorem cutoffWeylNumberRoot_action (f : OneBoson) (N : ℕ) (u : BosonicFockSpace) :
    cutoffWeylNumberRoot f N u=numberPower Sector (1/2)
      (numberConjugationHalfInput (weylNumberInput f (numberCutoffStrongInput N u))) := by
  have h := numberHalfExtended_graph f (numberCutoffFormLift N u)
  rw [numberCutoffFormLift_embedding] at h
  change (weylUnitary f (cutoff Sector N u),cutoffWeylNumberRoot f N u) ∈ (numberPower Sector (1/2)).graph at h
  exact (numberPower Sector (1/2)).mem_graph_snd_inj h ((numberPower Sector (1/2)).mem_graph _) rfl

theorem cutoffWeylNumberRoot_bound (f : OneBoson) (N : ℕ) (u : BosonicFockSpace) :
    ‖cutoffWeylNumberRoot f N u‖ ≤ (Real.sqrt (N:ℝ)+‖f‖)*‖u‖ := by
  have h := numberHalfExtended_sharp f (numberCutoffFormLift N u)
  rw [numberCutoffFormLift_embedding] at h
  calc
    _ ≤ ‖numberHalfMap (numberCutoffFormLift N u)‖+‖f‖*‖cutoff Sector N u‖ := h
    _ ≤ Real.sqrt (N:ℝ)*‖u‖+‖f‖*‖u‖ := add_le_add
      (numberHalfMap_numberCutoffFormLift_bound N u)
      (mul_le_mul_of_nonneg_left (cutoff_norm_le Sector N u) (norm_nonneg f))
    _ = _ := by ring

theorem cutoffWeylNumberRoot_opNorm (f : OneBoson) (N : ℕ) :
    ‖cutoffWeylNumberRoot f N‖ ≤ Real.sqrt (N:ℝ)+‖f‖ :=
  (cutoffWeylNumberRoot f N).opNorm_le_bound (by positivity) (cutoffWeylNumberRoot_bound f N)

theorem cutoffWeylNumberCompression_action (f : OneBoson) (N : ℕ) (u : BosonicFockSpace) :
    cutoffWeylNumberCompression f N u=cutoff Sector N
      ((weylUnitary f).symm (numberOperator (weylNumberInput f (numberCutoffStrongInput N u)))) := by
  apply ext_inner_left ℂ
  intro x
  calc
    _ = inner ℂ (cutoffWeylNumberRoot f N x) (cutoffWeylNumberRoot f N u) :=
      (cutoffWeylNumberRoot f N).adjoint_inner_right x (cutoffWeylNumberRoot f N u)
    _ = inner ℂ
        (numberPower Sector (1/2) (numberConjugationHalfInput (weylNumberInput f (numberCutoffStrongInput N x))))
        (numberPower Sector (1/2) (numberConjugationHalfInput (weylNumberInput f (numberCutoffStrongInput N u)))) :=
      congrArg₂ (fun v w : BosonicFockSpace => inner ℂ v w)
        (cutoffWeylNumberRoot_action f N x) (cutoffWeylNumberRoot_action f N u)
    _ = inner ℂ (weylNumberInput f (numberCutoffStrongInput N x)).val
        (numberOperator (weylNumberInput f (numberCutoffStrongInput N u))) := number_half_pairing_on_number _ _
    _ = inner ℂ (cutoff Sector N x)
        ((weylUnitary f).symm (numberOperator (weylNumberInput f (numberCutoffStrongInput N u)))) := by
      have h := (weylUnitary f).inner_map_map (cutoff Sector N x)
        ((weylUnitary f).symm (numberOperator (weylNumberInput f (numberCutoffStrongInput N u))))
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      exact h
    _ = _ := cutoff_pairing Sector N x _

/-- The source positive-compression square bound, obtained from its actual
Gram representation, so no additive ambient-norm term appears. -/
theorem cutoffWeylNumberCompression_square_bound (f : OneBoson) (N : ℕ) (u : BosonicFockSpace) :
    ‖cutoffWeylNumberCompression f N u‖^2 ≤
      (Real.sqrt (N:ℝ)+‖f‖)^2*‖cutoffWeylNumberRoot f N u‖^2 := by
  have h := (cutoffWeylNumberRoot f N).adjoint.le_opNorm (cutoffWeylNumberRoot f N u)
  rw [LinearIsometryEquiv.norm_map] at h
  have hb : ‖cutoffWeylNumberCompression f N u‖ ≤
      (Real.sqrt (N:ℝ)+‖f‖)*‖cutoffWeylNumberRoot f N u‖ :=
    h.trans (mul_le_mul_of_nonneg_right (cutoffWeylNumberRoot_opNorm f N) (norm_nonneg _))
  have hs := (sq_le_sq₀ (norm_nonneg (cutoffWeylNumberCompression f N u))
    (by positivity : 0 ≤ (Real.sqrt (N:ℝ)+‖f‖)*‖cutoffWeylNumberRoot f N u‖)).mpr hb
  simpa only [mul_pow] using hs

end Spatial.Bosons

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem cutoff_eq_self_iff (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] (N : ℕ) (u : lp E 2) :
    cutoff E N u=u ↔ ∀ n : ℕ, N < n → u n=0 := by
  constructor
  · intro h n hn
    have he := congrArg (fun v : lp E 2 => v n) h
    rw [cutoff_apply,ite_eq_right (by omega : ¬n ≤ N)] at he
    exact he.symm
  · intro h
    apply lp.ext
    funext n
    rw [cutoff_apply]
    by_cases hn : n ≤ N
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn,h n (by omega)]

theorem cutoff_fixed_of_le (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] (N M : ℕ) (hNM : N ≤ M) (u : lp E 2)
    (hu : cutoff E N u=u) : cutoff E M u=u := by
  apply (cutoff_eq_self_iff E M u).mpr
  intro n hn
  exact (cutoff_eq_self_iff E N u).mp hu n (lt_of_le_of_lt hNM hn)

/-- The original linear field changes the particle number by at most one. -/
theorem ordinaryField_cutoff_succ (f : OneBoson) (N : ℕ) (u : (ordinaryField f).domain)
    (hu : cutoff Sector N u.val=u.val) :
    cutoff Sector (N+1) (ordinaryField f u)=ordinaryField f u := by
  have hz := (cutoff_eq_self_iff Sector N u.val).mp hu
  apply (cutoff_eq_self_iff Sector (N+1) (ordinaryField f u)).mpr
  intro n hn
  have ha : ordinaryAnnihilation f (ordinaryAnnihilationRootInput f u) n=0 := by
    rw [ordinaryAnnihilation_apply]
    change sectorAnnihilation ordinarySectorKernel (ordinaryKernel f) n (u.val (n+1))=0
    rw [hz (n+1) (by omega),map_zero]
  have hc : ordinaryCreation f (ordinaryCreationRootInput f u) n=0 := by
    cases n with
    | zero => exact ordinaryCreation_zero f _
    | succ n =>
      rw [ordinaryCreation_succ]
      change sectorCreation ordinarySectorKernel (ordinaryKernel f) n (u.val n)=0
      rw [hz n (by omega),map_zero]
  rw [ordinaryField_action]
  change ordinaryAnnihilation f (ordinaryAnnihilationRootInput f u) n+
    ordinaryCreation f (ordinaryCreationRootInput f u) n=0
  rw [ha,hc,zero_add]

theorem numberOperator_cutoff_fixed (N : ℕ) (u : numberOperator.domain)
    (hu : cutoff Sector N u.val=u.val) : cutoff Sector N (numberOperator u)=numberOperator u := by
  have hz := (cutoff_eq_self_iff Sector N u.val).mp hu
  apply (cutoff_eq_self_iff Sector N (numberOperator u)).mpr
  intro n hn
  rw [numberDiagonal_apply,hz n hn,smul_zero]

theorem numberConjugationFieldInput_val (f : OneBoson) (u : numberOperator.domain) :
    (numberConjugationFieldInput f (numberConjugationGraphInput u)).val=u.val := by
  have h := numberConjugationGraphInput_embedding u
  rw [numberDomainEmbedding_apply] at h
  exact h

/-- Strong Weyl conjugation gives the actual enlarged cutoff support of the
conjugated-number action. The displaced vector itself need not have a cutoff. -/
theorem weyl_number_conjugation_cutoff (f : OneBoson) (N : ℕ) (u : numberOperator.domain)
    (hu : cutoff Sector N u.val=u.val) :
    cutoff Sector (N+1) ((weylUnitary f).symm (numberOperator (weylNumberInput f u)))=
      (weylUnitary f).symm (numberOperator (weylNumberInput f u)) := by
  have hN := cutoff_fixed_of_le Sector N (N+1) (by omega) (numberOperator u) (numberOperator_cutoff_fixed N u hu)
  have hU := cutoff_fixed_of_le Sector N (N+1) (by omega) u.val hu
  have hfield := ordinaryField_cutoff_succ f N (numberConjugationFieldInput f (numberConjugationGraphInput u))
    (by rw [numberConjugationFieldInput_val]; exact hu)
  rw [weyl_number_conjugation,map_add,map_add,map_smul,hN,hfield,hU]

/-- On the original hard-cutoff input the bounded compression is exactly the
full conjugated-number action, with the source's single enlarged sector. -/
theorem cutoffWeylNumberCompression_on_cutoff (f : OneBoson) (N : ℕ) (u : numberOperator.domain)
    (hu : cutoff Sector N u.val=u.val) :
    cutoffWeylNumberCompression f (N+1) u.val=(weylUnitary f).symm (numberOperator (weylNumberInput f u)) := by
  have he : numberCutoffStrongInput (N+1) u.val=u :=
    Subtype.ext (cutoff_fixed_of_le Sector N (N+1) (by omega) u.val hu)
  rw [cutoffWeylNumberCompression_action,he,weyl_number_conjugation_cutoff f N u hu]

end Spatial.Bosons

end
end

section

noncomputable section
namespace Spatial.Bosons

/-- Exact second/first number-moment comparison from the original bounded
compression, before coupling scaling. No additive constant is present. -/
theorem weyl_number_second_moment_on_cutoff (f : OneBoson) (N : ℕ) (u : numberOperator.domain)
    (hu : cutoff Sector N u.val=u.val) :
    ‖numberOperator (weylNumberInput f u)‖^2 ≤
      (Real.sqrt (N+1 : ℕ)+‖f‖)^2*
      ‖numberPower Sector (1/2) (numberConjugationHalfInput (weylNumberInput f u))‖^2 := by
  have he : numberCutoffStrongInput (N+1) u.val=u :=
    Subtype.ext (cutoff_fixed_of_le Sector N (N+1) (by omega) u.val hu)
  have hA : cutoffWeylNumberRoot f (N+1) u.val=
      numberPower Sector (1/2) (numberConjugationHalfInput (weylNumberInput f u)) := by
    rw [cutoffWeylNumberRoot_action,he]
  have hG := cutoffWeylNumberCompression_on_cutoff f N u hu
  have hGn : ‖cutoffWeylNumberCompression f (N+1) u.val‖^2=‖numberOperator (weylNumberInput f u)‖^2 :=
    (congrArg (fun v : BosonicFockSpace => ‖v‖^2) hG).trans
      (congrArg (fun r : ℝ => r^2) ((weylUnitary f).symm.norm_map (numberOperator (weylNumberInput f u))))
  calc
    _ = ‖cutoffWeylNumberCompression f (N+1) u.val‖^2 := hGn.symm
    _ ≤ (Real.sqrt (N+1 : ℕ)+‖f‖)^2*‖cutoffWeylNumberRoot f (N+1) u.val‖^2 :=
      cutoffWeylNumberCompression_square_bound f (N+1) u.val
    _ = _ := congrArg (fun v : BosonicFockSpace => (Real.sqrt (N+1 : ℕ)+‖f‖)^2*‖v‖^2) hA

/-- A hard cutoff itself supplies the strong number domain; the Weyl domain
is derived on the actual displaced vector, not imposed as an extra input. -/
theorem weyl_number_second_moment_cutoff (f : OneBoson) (N : ℕ) (u : BosonicFockSpace)
    (hu : cutoff Sector N u=u) :
    ∃ w : numberOperator.domain, w.val=weylUnitary f u ∧
      ‖numberOperator w‖^2 ≤ (Real.sqrt (N+1 : ℕ)+‖f‖)^2*
        ‖numberPower Sector (1/2) (numberConjugationHalfInput w)‖^2 := by
  let v := numberCutoffStrongInput N u
  have hv : cutoff Sector N v.val=v.val :=
    congrArg (fun A : BosonicFockSpace →L[ℂ] BosonicFockSpace => A u) (cutoff_idempotent Sector N)
  refine ⟨weylNumberInput f v,?_,weyl_number_second_moment_on_cutoff f N v hv⟩
  exact congrArg (weylUnitary f) hu

end Spatial.Bosons

end
end

section

noncomputable section
namespace Spatial.Bosons

def displacedNumberMomentConstant (C₀ : ℝ) (b : OneBoson) : ℝ :=
  C₀ + 1 + 2 * ‖b‖ * Real.sqrt (C₀ + 1) + ‖b‖ ^ 2

theorem displacedNumberMomentConstant_bound (C₀ α : ℝ) (hC : 0 < C₀)
    (ha : 1 ≤ α) (b : OneBoson) (N : ℕ) (hN : (N : ℝ) ≤ C₀ * α ^ 2) :
    (α⁻¹ * (Real.sqrt (N + 1 : ℕ) + ‖-((α : ℂ) • b)‖)) ^ 2 ≤
      displacedNumberMomentConstant C₀ b := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr hp.le
  have hi1 : α⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr ha
  have hi2 : α⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hc : 0 ≤ C₀ + 1 := by linarith
  have hn : α⁻¹ ^ 2 * (N : ℝ) ≤ C₀ := by
    have h := mul_le_mul_of_nonneg_left hN (sq_nonneg α⁻¹)
    have he : α⁻¹ ^ 2 * (C₀ * α ^ 2) = C₀ := by field_simp
    exact h.trans_eq he
  have hn1 : α⁻¹ ^ 2 * ((N + 1 : ℕ) : ℝ) ≤ C₀ + 1 := by
    push_cast
    nlinarith
  have hs : α⁻¹ * Real.sqrt (N + 1 : ℕ) ≤ Real.sqrt (C₀ + 1) := by
    have hsq : (α⁻¹ * Real.sqrt (N + 1 : ℕ)) ^ 2 ≤
        (Real.sqrt (C₀ + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hc]
      exact hn1
    nlinarith [Real.sqrt_nonneg (C₀ + 1),
      mul_nonneg hi (Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ))]
  have hf : ‖-((α : ℂ) • b)‖ = α * ‖b‖ := by
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have he : α⁻¹ * (Real.sqrt (N + 1 : ℕ) + ‖-((α : ℂ) • b)‖) =
      α⁻¹ * Real.sqrt (N + 1 : ℕ) + ‖b‖ := by
    rw [hf, mul_add, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [he]
  have hsum : (α⁻¹ * Real.sqrt (N + 1 : ℕ) + ‖b‖) ^ 2 ≤
      (Real.sqrt (C₀ + 1) + ‖b‖) ^ 2 := by
    nlinarith [norm_nonneg b, Real.sqrt_nonneg (C₀ + 1),
      mul_nonneg hi (Real.sqrt_nonneg ((N + 1 : ℕ) : ℝ))]
  have heq : (Real.sqrt (C₀ + 1) + ‖b‖) ^ 2 = displacedNumberMomentConstant C₀ b := by
    unfold displacedNumberMomentConstant
    nlinarith [Real.sq_sqrt hc]
  exact hsum.trans_eq heq

end Spatial.Bosons

end
end

section

noncomputable section
namespace Spatial.Bosons

/-- Exact source second moment, with the strong number domain constructed from
    the original hard cutoff. No normalization or additive norm term is used. -/
theorem displacedNumberSecondMoment (C₀ α : ℝ) (hC : 0 < C₀) (ha : 1 ≤ α)
    (b : OneBoson) (u : BosonicFockSpace)
    (hu : cutoff Sector ⌊C₀ * α ^ 2⌋₊ u = u) :
    ∃ w : numberOperator.domain, w.val = (weylUnitary ((α : ℂ) • b)).symm u ∧
      α⁻¹ ^ 4 * ‖numberOperator w‖ ^ 2 ≤
        displacedNumberMomentConstant C₀ b * α⁻¹ ^ 2 *
          ‖numberPower Sector (1 / 2) (numberConjugationHalfInput w)‖ ^ 2 := by
  obtain ⟨w, hw, hm⟩ := weyl_number_second_moment_cutoff (-((α : ℂ) • b))
    ⌊C₀ * α ^ 2⌋₊ u hu
  refine ⟨w, ?_, ?_⟩
  · rw [weylUnitary_symm]
    exact hw
  · have hc := displacedNumberMomentConstant_bound C₀ α hC ha b
      ⌊C₀ * α ^ 2⌋₊ (Nat.floor_le (mul_nonneg hC.le (sq_nonneg α)))
    have h₁ := mul_le_mul_of_nonneg_left hm (pow_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α)) 4)
    have h₂ := mul_le_mul_of_nonneg_right hc
      (mul_nonneg (sq_nonneg α⁻¹)
        (sq_nonneg ‖numberPower Sector (1 / 2) (numberConjugationHalfInput w)‖))
    nlinarith only [h₁, h₂]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The actual strong number output, recovered from the compression on the
    original cutoff subspace. -/
def cutoffWeylStrongNumberOutput (f : OneBoson) (N : ℕ) :
    BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  (weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (cutoffWeylNumberCompression f (N + 1))

theorem cutoffWeylStrongNumberOutput_action (f : OneBoson) (N : ℕ)
    (u : numberOperator.domain) (hu : cutoff Sector N u.val = u.val) :
    cutoffWeylStrongNumberOutput f N u.val = numberOperator (weylNumberInput f u) := by
  change weylUnitary f (cutoffWeylNumberCompression f (N + 1) u.val) = _
  rw [cutoffWeylNumberCompression_on_cutoff f N u hu,
    LinearIsometryEquiv.apply_symm_apply]

theorem bochnerWeylCutoff_number_graphs (f : OneBoson) (N : ℕ)
    (U : BochnerFock μ Sector) (hU : amplify μ (cutoff Sector N) U = U) :
    let W := amplify μ (weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap U
    (W, amplify μ (cutoffWeylStrongNumberOutput f N) U) ∈
      (bochnerDiagonal μ Sector (fun n => (n : ℝ))).graph ∧
    (W, amplify μ (cutoffWeylNumberRoot f (N + 1)) U) ∈
      (bochnerNumberPower μ Sector (1 / 2)).graph := by
  have hc : ∀ᵐ x ∂μ, cutoff Sector N (U x) = U x := by
    have h := amplify_ae μ (cutoff Sector N) U
    rw [hU] at h
    exact h.symm
  have hw := amplify_ae μ (weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap U
  have hn := amplify_ae μ (cutoffWeylStrongNumberOutput f N) U
  have hh := amplify_ae μ (cutoffWeylNumberRoot f (N + 1)) U
  constructor
  · apply (bochnerDiagonal_graph_iff_ae μ Sector (fun n => (n : ℝ)) _ _).mpr
    filter_upwards [hc, hw, hn] with x hx hW hN
    rw [hW, hN]
    let v := numberCutoffStrongInput N (U x)
    have hv : v.val = U x := hx
    have hcv : cutoff Sector N v.val = v.val := by rw [hv]; exact hx
    have he := cutoffWeylStrongNumberOutput_action f N v hcv
    rw [hv] at he
    rw [he]
    exact numberOperator.mem_graph_iff.mpr ⟨weylNumberInput f v, congrArg (weylUnitary f) hv, rfl⟩
  · apply (bochnerDiagonal_graph_iff_ae μ Sector (numberPowerCoefficient (1 / 2)) _ _).mpr
    filter_upwards [hc, hw, hh] with x hx hW hH
    rw [hW, hH]
    have hM : cutoff Sector (N + 1) (U x) = U x :=
      cutoff_fixed_of_le Sector N (N + 1) (by omega) (U x) hx
    rw [cutoffWeylNumberRoot_action]
    exact (numberPower Sector (1 / 2)).mem_graph_iff.mpr
      ⟨numberConjugationHalfInput (weylNumberInput f (numberCutoffStrongInput (N + 1) (U x))),
        congrArg (weylUnitary f) hM, rfl⟩

end Spatial.Bosons

end
end
