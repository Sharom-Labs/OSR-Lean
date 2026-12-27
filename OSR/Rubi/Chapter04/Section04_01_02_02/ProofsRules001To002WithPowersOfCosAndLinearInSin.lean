module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "x"))) (.var "n"))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19101
  description := "RUBI 4.1.2.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:1" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (ds : ∀ z, HasDerivAt I.sin (I.cos z) z) :
    SubstitutionHolds I "x" rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.conditions rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.body rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.result rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.integrals rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.body (rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have g := hc _ (show rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, Condition.Holds, Defined, eval] at g
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, Defined, eval] at ht
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := ht
  let z := env "e"+env "f"*t
  let v := env "b"*I.sin z
  have sub : env "c"+env "d"*(env "b")⁻¹*v = env "c"+env "d"*I.sin z := by dsimp [v]; field_simp [g.1]
  have du : m<0 → ∀ᶠ w in 𝓝 v, env "a"+w≠0 :=
    fun h => (continuousAt_const.add continuousAt_id).eventually_ne (dm h)
  have dw : n<0 → ∀ᶠ w in 𝓝 v, env "c"+env "d"*(env "b")⁻¹*w≠0 :=
    fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (show env "c"+env "d"*(env "b")⁻¹*v ≠ 0 by rw [sub]; exact dn h)
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have dV := ((ds z).comp t dz).const_mul (env "b")
  rnorm [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, im, hm, hn]
  refine ⟨g, ⟨du,g.1,dw⟩, _, dV, ?_⟩
  dsimp [v,z] at sub
  rw [sub]
  field_simp [g.1,g.2]
  ring

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.Holds .real := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.Holds .complex := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion with
  id := rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), (.int (.var "n")), (.or (.or (.gt (.int 0) (.var "p")) (.gt (.var "n") (.int 0))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1)))), (.or (.or (.gt (.int 0) (.var "p")) (.gt (.var "n") (.int 0))) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.app2 .mul (.int (-1)) (.var "n")))), (.or (.or (.gt (.int 0) (.var "p")) (.gt (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.var "n"))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1)))), (.or (.or (.gt (.int 0) (.var "p")) (.gt (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.var "n"))) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.app2 .mul (.int (-1)) (.var "n")))), (.or (.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.gt (.var "n") (.int 0))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1)))), (.or (.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.gt (.var "n") (.int 0))) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.app2 .mul (.int (-1)) (.var "n")))), (.or (.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.gt (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.var "n"))) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.app2 .add (.var "p") (.int 1)))), (.or (.or (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.gt (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.var "n"))) (.gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.app2 .mul (.int (-1)) (.var "n"))))] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_integrand_eq_result_algebraically (a b d s w v : ℝ) (hd : d ≠ 0) :
  ((w*v)*(a+(b*s))) =
  ((a*(w*v))+((b*(d)⁻¹)*(w*(v*(d*s))))) := by
  field_simp [hd]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.body (rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.result) (Section04.leftFactorOfSecondSummandOrZero rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards t source
  have repair := guards _ (show rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions.getLast! ∈ rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real] at repair
  norm_num [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨p,hp,pd⟩,n,hn,nd⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hnShift1 : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 := Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have identity := rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (Real.sin (env "e" + env "f" * t)) ((Real.cos (env "e" + env "f" * t))^p) ((env "d" * (Real.sin (env "e" + env "f" * t)))^n) repair

  norm_num [-mul_inv_rev,-inv_pow] at nStep1
  norm_num [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow,hp,hn,hnShift1]
  and_intros <;> first | (solve | simpa only [nStep1,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; exact nd (by omega))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule039CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution
  _root_.OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.2 #1: substituting `b sin (e + f x)`. -/
theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.conditions
      rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.body
      rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.result rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.integrals
        rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb, hf⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  have e1 : c + d * b⁻¹ * (b * I.sin (e + f * t)) = c + d * I.sin (e + f * t) := by field_simp
  have h0 : P.powDefined (a + 1 * (b * I.sin (e + f * t))) m := by
    simpa using hb1.self_of_nhds
  refine ⟨⟨by simpa using K.defined_affine_nhds h0, Or.inl hb,
      K.defined_affine_nhds (e1 ▸ hb2.self_of_nhds)⟩, fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  rw [e1] at h1
  exact ((h1.comp t ((Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t).const_mul b)).const_mul _).congr_deriv (by
    field_simp)

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_real : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_complex : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution_holds_complex_integer_exponents : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution, rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution_holds_complex : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution, rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution_holds_real : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution, rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution_holds_real_integer_exponents : rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution, rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents
