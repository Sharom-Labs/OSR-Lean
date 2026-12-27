module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules015To029WithPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules030To042WithPowersOfQuadraticInCosOrSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_04_02.Lemmas.LeftFactors
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.ConstantAngle -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_two

def Section04_01_04_02.leftFactorOrSelf : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "x")) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 12640
  description := "RUBI 4.1.4.2 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):29" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#29"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_two
open Lean.Parser.Tactic

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.complex _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result))
    ((rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelf, Defined, eval, FieldInterpretation.complex] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelf, Defined, eval, derivativeExpr, IsDifferentiable, FieldInterpretation.complex, DerivativeLaws.complex, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Complex.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "x")) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 13538
  description := "RUBI 4.1.4.2 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):30" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#30"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_two
open Lean.Parser.Tactic

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.complex _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result))
    ((rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelf, Defined, eval, FieldInterpretation.complex] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelf, Defined, eval, derivativeExpr, IsDifferentiable, FieldInterpretation.complex, DerivativeLaws.complex, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Complex.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open Lean.Parser.Tactic

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result))
    ((rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, derivativeExpr, IsDifferentiable, FieldInterpretation.real, DerivativeLaws.real, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Real.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

set_option maxHeartbeats 800000 in
theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.body rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result))
    ((rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hΔ := hcs _ List.mem_cons_self
  have hbd := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hΔ hbd
  have ht := hF.self_of_nhds
  trigSimp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, FieldInterpretation.real] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Section04_01_04_02.leftFactorOrSelfDuplicate, Defined, eval, derivativeExpr, IsDifferentiable, FieldInterpretation.real, DerivativeLaws.real, Expr.varList]
  all_goals try solve | (repeat' apply And.intro) <;> assumption
  clear hcs hF
  generalize Real.sin (env "e"+env "f"*t) = S at *
  generalize hu : env "a"+env "b"*S = U at *
  generalize hv : env "c"+env "d"*S = V at *
  generalize hδ : env "b"*env "c" + -(env "a"*env "d") = D at *
  field_simp [*]
  rw [← hu, ← hv, ← hδ]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.conditions rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.body
        rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.result rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hF (by
      linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hF (by
      linear_combination (a + b * I.sin (e + f * x)) * h)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨hn2, hn4⟩, ⟨⟨mul_ne_zero (H8) (H9), mul_ne_zero (H8) (H1)⟩, mul_ne_zero (H9) (H1)⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_real : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_complex : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.conditions rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.body
        rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.result rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hF (by
      linear_combination (c + d * I.sin (e + f * x)) * h)
  have hn2 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hF (by
      linear_combination (a + b * I.sin (e + f * x)) * h)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨hn2, hn4⟩, ⟨⟨mul_ne_zero (H7) (H8), mul_ne_zero (H7) (H1)⟩, mul_ne_zero (H8) (H1)⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_real : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_complex : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy, rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy, rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule029QuadraticInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy, rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy, rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule030QuadraticBinomialInSinOverTwoFactorsOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents
