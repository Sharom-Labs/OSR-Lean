module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Rubi.Chapter01.Section01_02_01_02.RuleLemmas
import OSR.Rubi.Chapter01.Section01_02_01_03.Lemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.Algebraic
import OSR.Toolkit.PerfectSquarePower
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.HoldsIn I := by
  exact Toolkit.reduction_holds_of_constant_right_factor C rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase.conditions Toolkit.productOfLinearPowersMAndN Toolkit.powerPOfQuadraticABC Toolkit.aPowerP (by decide)
    (by simp [Toolkit.productOfLinearPowersMAndN, Toolkit.powerMOfLinearDE, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) Toolkit.quadratic_power_eq_constant_of_constant_case

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_real_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.Holds .real :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_complex_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.Holds .complex :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section

open OSR OSR.Calculus

def rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate : CalculusRule := {rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting with
  id := rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at rel
  have guard := gs rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hn] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hn,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate,rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hm,hn,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_real  :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.integrals[0].2 _root_.OSR.Toolkit.eOverGPowerM := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,Condition.Holds] at rel
  have ratioPos := gs rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,Condition.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn,hp] at source
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have vj := (intValue?_eq_some_iff _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq_some_iff _ _).2 (by rw [vm,vj];push_cast;ring)
  project [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := left_ne_zero_of_mul (ne_of_gt ratioPos.2)
  have fac := linear_eq_ratio_mul_linear (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := zpow_add_with_base_ne_zero (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.eOverGPowerM) (by decide) (rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_real)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.conditions rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.body rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.result
      rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase, Toolkit.productOfLinearPowersMAndN, Toolkit.powerMOfLinearDE, Toolkit.aPowerP, Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, DefinedWithPowers, evalWithPowers,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, K.pow_two] at hcs hF ⊢
  obtain ⟨hb, -, hc⟩ := hcs
  simp [hc] at hb hF ⊢
  simp [hb] at hF ⊢
  refine ⟨hF.1, fun Φ h1 => ⟨hF.2, ?_⟩⟩
  simpa only [mul_comm (P.pow (env "a") (env "p"))] using
    h1.const_mul (P.pow (env "a") (env "p"))

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_real : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_complex : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #4: the quadratic has discriminant `0`, and `p` is an integer. -/
theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨h, hp, he, hm, hg, hn, ha, hb, hc, hp0⟩ := hcs
  obtain ⟨k, rfl⟩ := exists_eq_intCast_of_toInt? hp
  obtain ⟨hD, hQ⟩ := hF
  have hL := fun x hx => Toolkit.perfect_square_pow K k h hc x hx
  have hck := zpow_ne_zero k hc
  refine ⟨⟨hD, hQ.mono fun x hx => (hL x hx).1⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simpa [K.pow_int] using And.intro (K.int_defined c k hc) (Or.inl hck)
  · rw [(hL t hQ.self_of_nhds).2]
    exact (hΦ.const_mul _).congr_deriv (by ring)

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem Section01_02_01_03.complex_pow_add (u m n : ℂ) (hm : PowerExtension.complex.powDefined u m)
    (hn : PowerExtension.complex.powDefined u n) : PowerExtension.complex.powDefined u (m + n) ∧
    PowerExtension.complex.pow u (m + n) = PowerExtension.complex.pow u m * PowerExtension.complex.pow u n := by
  refine ⟨?_, Complex.cpow_add _ _ (PowerDerivativeLaws.complex.ne_zero _ _ hm)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, j, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, k, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, j + k, by push_cast; rfl⟩

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (scale : ∀ r u m : 𝕜, I.lt 0 r → P.powDefined (r * u) m →
      r ≠ 0 ∧ P.powDefined r m ∧ P.powDefined u m ∧ P.pow (r * u) m = P.pow r m * P.pow u m)
    (combine : ∀ u m n : 𝕜, P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n) ∧ P.pow u (m + n) = P.pow u m * P.pow u n) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.body
      rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, hg, hr⟩ := hcs
  have hg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hg
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  let r := e * g⁻¹
  have factor (z : 𝕜) : d + e * z = r * (f + g * z) := by
    dsimp [r]
    field_simp
    linear_combination -hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) n) :
      P.powDefined r m ∧ P.powDefined (f + g * z) (m + n) ∧
      P.pow (d + e * z) m * P.pow (f + g * z) n = P.pow r m * P.pow (f + g * z) (m + n) := by
    rw [factor] at h₁ ⊢
    obtain ⟨-, hR, hM', hpow⟩ := scale r (f + g * z) m hr h₁
    obtain ⟨hh, hsum⟩ := combine (f + g * z) m n hM' h₂
    exact ⟨hR, hh, by rw [hpow, hsum, mul_assoc]⟩
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  obtain ⟨hR, -, heq⟩ := step t hL.self_of_nhds hM.self_of_nhds
  refine ⟨⟨hg, hR⟩, ?_⟩
  rw [heq, mul_assoc]
  exact h.const_mul (P.pow r m)

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := by
  apply rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real _ Section01_02_01_03.real_pow_add
  intro r u m hr hm
  change 0 < r at hr
  refine ⟨hr.ne', Or.inl hr, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have hu := pos_of_mul_pos_right h hr.le
    exact ⟨Or.inl hu, Real.mul_rpow hr.le hu.le⟩
  · exact ⟨Or.inr ⟨right_ne_zero_of_mul h, j, rfl⟩,
      by simp [PowerExtension.real, Real.rpow_intCast, mul_zpow]⟩

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  apply rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex _ Section01_02_01_03.complex_pow_add
  intro r u m hr hm
  change (0 : ℂ).im = 0 ∧ r.im = 0 ∧ (0 : ℂ).re < r.re at hr
  obtain ⟨-, hi, hp⟩ := hr
  have hr' : r = (r.re : ℂ) := Complex.ext rfl (by simpa using hi)
  have hs : r ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have h0 := PowerDerivativeLaws.complex.ne_zero _ _ hm
  have hu := right_ne_zero_of_mul h0
  refine ⟨left_ne_zero_of_mul h0, Or.inl hs, ?_⟩
  rcases hm with h | ⟨h, j, rfl⟩
  · have harg : (r * u).arg = u.arg := by rw [hr', Complex.arg_real_mul _ hp]
    have hu' : u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
      ⟨harg ▸ Complex.slitPlane_arg_ne_pi h, hu⟩
    refine ⟨Or.inl hu', Complex.mul_cpow ?_ _⟩
    rw [show r.arg = 0 from Complex.arg_eq_zero_iff.mpr ⟨hp.le, hi⟩, zero_add]
    exact u.arg_mem_Ioc
  · exact ⟨Or.inr ⟨hu, j, rfl⟩, by simp [PowerExtension.complex, Complex.cpow_intCast, mul_zpow]⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

open OSR.Toolkit (WeightedRecurrenceStep assignmentWithUAndX rewriting_holds_of_weighted_recurrence scaled_rewriting_holds_of_weighted_recurrence)

open OSR.Toolkit (quadratic_eq_mul_linear_of_root zpow_add_with_base_ne_zero)

open OSR.Toolkit (linear_eq_ratio_mul_linear)

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_complex :
    Toolkit.WeightedRecurrenceStep FieldInterpretation.complex rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.integrals[0].2 _root_.OSR.Toolkit.eOverGPowerM := by
  intro env gs z w source
  have im : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Defined, eval, FieldInterpretation.complex, Condition.Holds] at rel
  have ratioPos := gs rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Defined, eval, im, FieldInterpretation.complex, Condition.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm] at source
  rcases hn : intValue? (env "n") with _|jn
  · simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm, hn] at source
  rcases hp : intValue? (env "p") with _|jp
  · simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting, Toolkit.assignmentWithUAndX, Defined, eval, i2, FieldInterpretation.complex, hm, hn, hp] at source
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have vj := (intValue?_eq_some_iff _ _).1 hn
  have hsum : intValue? (env "m"+env "n")=some (jm+jn) := (intValue?_eq_some_iff _ _).2 (by rw [vm,vj];push_cast;ring)
  simp [rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting,Toolkit.assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.complex,_root_.OSR.Toolkit.eOverGPowerM,hm,hn,hp,hsum] at source ⊢
  have hg := ratioPos.1
  have he : env "e"≠0 := by
    intro h
    simp [h] at ratioPos
  have fac := Toolkit.linear_eq_ratio_mul_linear (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := Toolkit.zpow_add_with_base_ne_zero (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting.Holds .complex :=
  Toolkit.scaled_rewriting_holds_of_weighted_recurrence (C := _root_.OSR.Toolkit.eOverGPowerM) (by decide) rubi01_02_01_03Rule002TwoLinearPowersTimesQuadraticPowerRewriting_weightedRecurrenceStep_complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting, rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting, rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Rule004TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents
