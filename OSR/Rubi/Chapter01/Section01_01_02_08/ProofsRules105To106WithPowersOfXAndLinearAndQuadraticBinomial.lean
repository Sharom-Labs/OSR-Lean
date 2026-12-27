module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate : CalculusRule := {rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion with
  id := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.id ++ "Nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0), .ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux   : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  have nz2 : env "d" ≠ 0 := by
    have tmp := guards (rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  have positiveRoot : ∀ᶠ z in 𝓝 t, 0<env "e"*z := by
    have d : ∀ᶠ z in 𝓝 t, 0≤env "e"*z := by
      filter_upwards [source] with z h
      esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h
      tauto
    have ht : 0<env "e"*t := by
      by_contra! h
      have zero := le_antisymm h d.self_of_nhds
      have tt : t=0 := (mul_eq_zero.mp zero).resolve_left nz
      subst t
      rcases lt_or_gt_of_ne nz with hn|hp
      · obtain ⟨z,hz,hv⟩ := (d.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0:ℝ), 0≤env "e"*z ∧ 0<z).exists
        exact (not_lt.mpr hz) (mul_neg_of_neg_of_pos hn hv)
      · obtain ⟨z,hz,hv⟩ := (d.filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ z in 𝓝[<] (0:ℝ), 0≤env "e"*z ∧ z<0).exists
        exact (not_lt.mpr hz) (mul_neg_of_pos_of_neg hp hv)
    exact (continuousAt_const (y := (0:ℝ))).eventually_lt (continuous_const.mul continuous_id).continuousAt ht
  constructor
  · intro j mem
    esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,positiveRoot] with z h zpos <;> esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h ⊢
    all_goals
      have hz0 : z ≠ 0 := right_ne_zero_of_mul zpos.ne'
      simp_all [Real.sqrt_eq_zero']
      exact h.2.2.2.ne'
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,assignmentWithIntegralValues,nz,nz2]
    · have h := (h1.const_mul (((env "e")*((env "d")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((env "c")*(env "e")*((env "d")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real]
        have ht := positiveRoot.self_of_nhds
        have hR := Real.sq_sqrt ht.le
        have hR0 := (Real.sqrt_pos.mpr ht).ne'
        obtain ⟨_,_,hb,hq⟩ := hs
        generalize varR : Real.sqrt (env "e"*t) = R at hR hR0 ⊢
        generalize varQ : Real.sqrt (env "a"+env "b"*t^2) = Q at hq ⊢
        field_simp [hR0,hq,hb,nz,nz2]
        linear_combination (env "d") * hR

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.Holds .real := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #167: rewriting as another integral. -/
theorem rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions
      rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result
      rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow (c + d * t) n = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp

theorem rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule105XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- A square root of `e x` that is defined near `t` is taken at `e t ≠ 0`. -/
theorem Section01_01_02_08.real_radicand_ne_zero_of_eventually_rootDefined (e t : ℝ) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, FieldInterpretation.real.rootDefined (e * v) 2) : e * t ≠ 0 := by
  intro h0
  obtain rfl := (mul_eq_zero.1 h0).resolve_left he
  have ht : Tendsto (fun s : ℝ => -s / e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => -s / e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  rw [mul_div_cancel₀ _ he] at hs
  simp only [FieldInterpretation.real] at hs
  linarith [hs.2, Set.mem_Ioi.1 hp]

theorem Section01_01_02_08.complex_radicand_ne_zero_of_eventually_rootDefined (e t : ℂ) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, FieldInterpretation.complex.rootDefined (e * v) 2) : e * t ≠ 0 := by
  intro h0
  obtain rfl := (mul_eq_zero.1 h0).resolve_left he
  have ht : Tendsto (fun s : ℝ => -(s : ℂ) / e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => -(s : ℂ) / e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hp := Set.mem_Ioi.1 hp
  rw [mul_div_cancel₀ _ he] at hs
  simp only [FieldInterpretation.complex] at hs
  rcases hs.2 with hs | hs
  · rw [Complex.mem_slitPlane_iff] at hs
    simp at hs
    linarith
  · simp at hs
    exact hp.ne' hs

theorem Section01_01_02_08.real_root_sq (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2) :
    FieldInterpretation.real.root u 2 ^ 2 = u := Real.sq_sqrt hu.2

theorem Section01_01_02_08.complex_root_sq (u : ℂ) (_ : FieldInterpretation.complex.rootDefined u 2) :
    FieldInterpretation.complex.root u 2 ^ 2 = u := Complex.cpow_ofNat_inv_pow _ 2

omit [CharZero 𝕜] in
/-- Release #106: `x / (c + d x) = (1 - c / (c + d x)) / d` next to two square roots. -/
theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (square : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u)
    (inner : ∀ e t : 𝕜, e ≠ 0 → (∀ᶠ v in 𝓝 t, I.rootDefined (e * v) 2) → e * t ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hd⟩ := hcs
  obtain ⟨hR, hQ, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 ∧ I.root (a + b * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  have het := inner e t he hR
  have hr (x : 𝕜) (h : I.rootDefined (e * x) 2) (h0 : x ≠ 0) : I.root (e * x) 2 ≠ 0 :=
    fun h' => mul_ne_zero he h0 (by rw [← square _ h, h']; ring)
  have hR1 : ∀ᶠ x in 𝓝 t, I.root (e * x) 2 ≠ 0 := by
    filter_upwards [hR, eventually_ne_nhds (right_ne_zero_of_mul het)] with x h h0 using hr x h h0
  obtain ⟨hC0, hQ0⟩ := hz.self_of_nhds
  have hR0 := hR1.self_of_nhds
  have hr2 := square _ hR.self_of_nhds
  refine ⟨⟨⟨⟨hR, hQ⟩, (hR1.and hz).mono fun x h => Or.inl ⟨h.1, h.2.2⟩⟩,
    ⟨hR, hQ⟩, (hR1.and hz).mono fun x h => Or.inl ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e * d⁻¹)).add (h2.const_mul (-(c * e * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e * t) 2 = R at *
  generalize I.root (a + b * t ^ 2) 2 = Q at *
  generalize hzC : c + d * t = C at hC0 ⊢
  field_simp
  rw [← hzC]
  linear_combination d * hr2

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Section01_01_02_08.real_root_sq Section01_01_02_08.real_radicand_ne_zero_of_eventually_rootDefined

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Section01_01_02_08.complex_root_sq Section01_01_02_08.complex_radicand_ne_zero_of_eventually_rootDefined

theorem rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion, rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion, rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion, rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents
