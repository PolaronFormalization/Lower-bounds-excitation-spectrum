module

public import Mathlib.MeasureTheory.Group.Measure
public import StrongCoupling.Classical.Hessian.Operator.Definition

/-!
# Injectivity of the response operator K
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

namespace StrongCoupling.Pekar

theorem sobolevOperator_injective : Function.Injective sobolevOperator := by
  intro u v huv
  have hg : homogeneousGradient u = homogeneousGradient v := by
    apply homogeneousSobolevValue_injective
    exact huv
  have hz : homogeneousGradient (u - v) = 0 := by
    rw [map_sub, hg, sub_self]
  have hn : ‖u - v‖ = 0 := by
    rw [← homogeneousGradient_norm, hz, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem responseOperator_zero_response
    (η : Lp ℝ 2 (volume : Measure ℝ³))
    (hK : responseOperator η = 0) : electronResponse η = 0 := by
  have hm := electronResponse_mem η
  have hd := responseOperator_diagonal η
  rw [hK, inner_zero_right] at hd
  obtain ⟨c, C, hc, hC, hco⟩ := exists_electronForm_h1_equivalence
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
    hessianRealProfile hessianRealProfile_contDiff hessianRealProfile_pos
    hessianRealProfile_ae
  have hb := (hco (electronResponse η)
    ((mem_electronOrthogonal centeredMinimizer _).mp hm)).1
  rw [← hd] at hb
  have hprod : c * ‖electronResponse η‖ ^ 2 = 0 := by
    exact le_antisymm hb (mul_nonneg hc.le (sq_nonneg _))
  have hnorm : ‖electronResponse η‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hc.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem chosenReducedInverse_ground_zero :
    reducedInverseL2 centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy hessianRealProfile
      hessianRealProfile_contDiff hessianRealProfile_pos
      hessianRealProfile_ae
      (centeredMinimizer.val (MultiIndex.zero 1)) = 0 := by
  let ψ := centeredMinimizer.val (MultiIndex.zero 1)
  let h := reducedInverseH1 centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile
    hessianRealProfile_contDiff hessianRealProfile_pos
    hessianRealProfile_ae ψ
  have hm : h ∈ electronOrthogonal centeredMinimizer :=
    reducedInverseH1_mem centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy hessianRealProfile
      hessianRealProfile_contDiff hessianRealProfile_pos
      hessianRealProfile_ae ψ
  have ho := (mem_electronOrthogonal centeredMinimizer h).mp hm
  have hp := reducedInverseL2_self_pairing centeredMinimizer
    centeredMinimizer_mass centeredMinimizer_energy
    hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae ψ
  have hf : electronForm centeredMinimizer h = 0 := by
    change ⟪h.val (MultiIndex.zero 1), ψ⟫_ℂ =
      (electronForm centeredMinimizer h : ℂ) at hp
    rw [ho] at hp
    exact_mod_cast hp.symm
  obtain ⟨c, C, hc, hC, hco⟩ := exists_electronForm_h1_equivalence
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
    hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae
  have hb := (hco h ((mem_electronOrthogonal centeredMinimizer h).mp hm)).1
  rw [hf] at hb
  have hprod : c * ‖h‖ ^ 2 = 0 := le_antisymm hb (mul_nonneg hc.le (sq_nonneg _))
  have hz : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hprod).resolve_left hc.ne'))
  change h.val (MultiIndex.zero 1) = 0
  rw [hz]
  rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem responseOperator_zero_forcing_ground
    (η : Lp ℝ 2 (volume : Measure ℝ³))
    (hK : responseOperator η = 0) :
    ∃ c : ℂ, hessianForcing η =
      c • centeredMinimizer.val (MultiIndex.zero 1) := by
  let ψ := centeredMinimizer.val (MultiIndex.zero 1)
  let f := hessianForcing η
  let c : ℂ := ⟪ψ, f⟫_ℂ
  have hunit : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    have hn : ‖ψ‖ = 1 := by
      nlinarith [centeredMinimizer_mass, norm_nonneg ψ]
    rw [hn]
    norm_num
  have horth : f - c • ψ ∈ electronL2Orthogonal centeredMinimizer := by
    apply (mem_electronL2Orthogonal centeredMinimizer _).mpr
    apply (inner_eq_zero_symm).mp
    change ⟪ψ, f - c • ψ⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, hunit, mul_one]
    exact sub_self c
  let R := reducedInverseL2 centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile
    hessianRealProfile_contDiff hessianRealProfile_pos
    hessianRealProfile_ae
  have hRf : R f = 0 := by
    change (electronResponse η).val (MultiIndex.zero 1) = 0
    rw [responseOperator_zero_response η hK]
    rfl
  have hRψ : R ψ = 0 := chosenReducedInverse_ground_zero
  have hRsub : R (f - c • ψ) = 0 := by
    rw [map_sub, map_smul, hRf, hRψ, smul_zero, sub_zero]
  have hz := reducedInverseL2_eq_zero centeredMinimizer
    centeredMinimizer_mass centeredMinimizer_energy
    hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae (f - c • ψ) horth hRsub
  exact ⟨c, sub_eq_zero.mp hz⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

/-- The existing reduced L² inverse is injective on its QL² domain. -/
theorem chosenReducedInverse_injective :
    Function.Injective (fun f : electronL2Orthogonal centeredMinimizer =>
      reducedInverseL2 centeredMinimizer centeredMinimizer_mass
        centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
        hessianRealProfile_pos hessianRealProfile_ae f.val) := by
  intro f g he
  let R := reducedInverseL2 centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae
  change R f.val = R g.val at he
  have hm : f.val-g.val ∈ electronL2Orthogonal centeredMinimizer := sub_mem f.property g.property
  have hz : R (f.val-g.val) = 0 := by rw [map_sub,he,sub_self]
  have hf := reducedInverseL2_eq_zero centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae _ hm hz
  exact Subtype.ext (sub_eq_zero.mp hf)

/-- The H¹-valued reduced inverse is injective on the orthogonal complement. -/
theorem chosenReducedInverseH1_injective :
    Function.Injective (fun f : electronL2Orthogonal centeredMinimizer =>
      reducedInverseH1 centeredMinimizer centeredMinimizer_mass
        centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
        hessianRealProfile_pos hessianRealProfile_ae f.val) := by
  intro f g he
  apply chosenReducedInverse_injective
  exact congrArg (fun h : WeakSpace 1 => h.val (MultiIndex.zero 1)) he

/-- The response operator K has trivial kernel on the real field space. -/
theorem responseOperator_eq_zero (η : F) (hK : responseOperator η = 0) : η = 0 := by
  obtain ⟨c,hf⟩ := responseOperator_zero_forcing_ground η hK
  let ψ := centeredMinimizer.val (MultiIndex.zero 1)
  let v := sobolevOperator (hessianRealFieldInclusion η)
  let P := hessianRieszProduct centeredRepresentative centeredRepresentative_memLp_three
    (hessianRealFieldInclusion η)
  change (-2 : ℂ) • P = c • ψ at hf
  have hv : v =ᵐ[volume] (fun _ => c/(-2 : ℂ)) := by
    filter_upwards [Lp.coeFn_smul (-2 : ℂ) P,
      hessianRieszProduct_ae centeredRepresentative centeredRepresentative_memLp_three
        (hessianRealFieldInclusion η), Lp.coeFn_smul c ψ,centeredRepresentative_ae]
      with x hs hp hc hψ
    change ψ x = centeredRepresentative x at hψ
    have he := congrArg (fun w : L²₃ => w x) hf
    rw [hs,hc] at he
    change (-2 : ℂ) * P x = c * ψ x at he
    change P x = centeredRepresentative x * v x at hp
    rw [hp,hψ] at he
    change (-2 : ℂ) * (centeredRepresentative x * v x) = c * centeredRepresentative x at he
    have hψne : centeredRepresentative x ≠ 0 := by
      intro hz
      have hh := centeredRepresentative_pos x
      rw [hz] at hh
      norm_num at hh
    have hval : (-2 : ℂ) * v x = c := by
      apply mul_left_cancel₀ hψne
      calc
        _ = (-2 : ℂ) * (centeredRepresentative x * v x) := by ring
        _ = c * centeredRepresentative x := he
        _ = _ := mul_comm _ _
    apply (eq_div_iff (by norm_num : (-2 : ℂ) ≠ 0)).mpr
    simpa only [mul_comm] using hval
  have hconst : MemLp (fun _ : ℝ³ => c/(-2 : ℂ)) 6 volume :=
    (Lp.memLp v).ae_eq hv
  have hvol : (volume : Measure ℝ³) univ = ⊤ :=
    measure_univ_of_isAddLeftInvariant volume
  have hc0 : c/(-2 : ℂ) = 0 :=
    ((memLp_const_iff (by norm_num : (6 : ENNReal) ≠ 0)
      (by norm_num : (6 : ENNReal) ≠ ⊤)).mp hconst).resolve_right (by simp only [hvol,lt_self_iff_false,not_false_eq_true])
  have hv0 : v = 0 := by
    apply Lp.ext
    filter_upwards [hv,Lp.coeFn_zero ℂ 6 (volume : Measure ℝ³)] with x hx hz
    exact hx.trans (hc0.trans hz.symm)
  have hη : hessianRealFieldInclusion η = 0 := by
    apply sobolevOperator_injective
    simpa only [map_zero] using hv0
  apply norm_eq_zero.mp
  rw [← norm_hessianRealFieldInclusion,hη,norm_zero]

theorem responseOperator_injective : Function.Injective responseOperator := by
  intro η ζ hEq
  have hz : responseOperator (η-ζ) = 0 := by rw [map_sub,hEq,sub_self]
  exact sub_eq_zero.mp (responseOperator_eq_zero (η-ζ) hz)

end StrongCoupling.Pekar

end
