module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules001To020
public import OSR.SymDeriv
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07.Lemmas
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.HoldsIn I := by
  refine Toolkit.reduction_holds_of_constant_right_factor C rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.conditions Toolkit.powerMOfLinearEF (Toolkit.powerOfAPlusBTimesFunction .arctanh "p" (Toolkit.linearExpression "c" "d"))
    (Toolkit.powerOfAPlusBTimesFunction .arctanh "p" (.var "c")) (by decide) (by simp [Toolkit.powerMOfLinearEF, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hd
  simp [Toolkit.powerOfAPlusBTimesFunction, Toolkit.linearExpression, Defined, eval, hd]

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_real_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.Holds .real :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_complex_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.Holds .complex :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase_holds_real_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase.Holds .real :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase_holds_complex_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase.Holds .complex :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19318
  description := "RUBI 7.3.2 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#9"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .complex := by
  refine Section07.linear_substitution_holds_complex rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals.head!.2 rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) ?_
  intro env hd v
  simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, Toolkit.complex_toInt_neg_one, hd, Section07.linear_after_shift_substitution_eq env hd]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19701
  description := "RUBI 7.3.5 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#9"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.Holds .complex :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex_integer_exponents

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19061
  description := "RUBI 7.3.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#1"

/-- integration.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19062
  description := "RUBI 7.3.2 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#10"

/-- integration.rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19704
  description := "RUBI 7.3.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:2" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#2"

/-- integration.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19638
  description := "RUBI 7.3.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#5"

/-- integration.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19383
  description := "RUBI 7.3.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#6"

/-- integration.rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10032
  description := "RUBI 7.3.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#7"

/-- integration.rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15211
  description := "RUBI 7.3.2 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#8"

/-- integration.rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19635
  description := "RUBI 7.3.5 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#1"

/-- integration.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19636
  description := "RUBI 7.3.5 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#10"

/-- integration.rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19380
  description := "RUBI 7.3.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:2" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#2"

/-- integration.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19315
  description := "RUBI 7.3.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#5"

/-- integration.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19059
  description := "RUBI 7.3.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#6"

/-- integration.rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10134
  description := "RUBI 7.3.5 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#7"

/-- integration.rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15219
  description := "RUBI 7.3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body →
      -1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1 := by
    intro w h
    simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hk0] at h
    tauto
  obtain ⟨h1, h2⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t), -1 < u ∧ u < 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u hu hv
    exact ⟨hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkp, hk0, hu.1, hu.2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkp]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals.map (·.1))
            rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs Φ "x" w) rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkp]
      field_simp

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs
  exact rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body →
      env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨h0, h1, h2⟩ := hD t hF.self_of_nhds
  have hinv : ContinuousAt (fun u : ℝ => u⁻¹) (env "c" + env "d" * t) :=
    continuousAt_inv₀ h0
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t), u ≠ 0 ∧ (-1 < u⁻¹ ∧ u⁻¹ < 1) := by
    filter_upwards [eventually_ne_nhds h0, hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
      hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u h0 hu hv
    exact ⟨h0, hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkp, hk0, Toolkit.intValue_real_neg_one, hu.1, hu.2.1, hu.2.2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals.map (·.1))
            rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs Φ "x" w) rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one]
      field_simp

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.substs
  exact rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hrel : env "d" * env "e" = env "c" * env "f" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0))
      (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    linear_combination -hrel
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        (-1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1) := by
    intro w h
    simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    tauto
  obtain ⟨hm0, h1, h2⟩ := hD t hF.self_of_nhds
  have hcf : ContinuousAt (fun u : ℝ => env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → env "f" * u * (env "d")⁻¹ ≠ 0) ∧ (-1 < u ∧ u < 1) := by
    by_cases hmn : m < 0
    · have hv : env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv),
        isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u h0 hu hv
      exact ⟨fun _ => h0, hu, hv⟩
    · filter_upwards [isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u hu hv
      exact ⟨fun h => absurd h hmn, hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at hu
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "f" * (env "c" + env "d" * t) * (env "d")⁻¹) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs Φ "x" w) rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp only [hlin]
      simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
      field_simp

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  exact rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    ring
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        (-1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1) := by
    intro w h
    simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    tauto
  obtain ⟨hm0, h1, h2⟩ := hD t hF.self_of_nhds
  have hcf : ContinuousAt (fun u : ℝ => (env "d" * env "e" + -(env "c" * env "f")) *
      (env "d")⁻¹ + env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
        env "f" * u * (env "d")⁻¹ ≠ 0) ∧ (-1 < u ∧ u < 1) := by
    by_cases hmn : m < 0
    · have hv : (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
          env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv),
        isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u h0 hu hv
      exact ⟨fun _ => h0, hu, hv⟩
    · filter_upwards [isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u hu hv
      exact ⟨fun h => absurd h hmn, hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "e" + env "f" * t) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, hlin]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals.map (·.1))
            rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs Φ "x" w) rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkm, hkp]
      field_simp

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs
  exact rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    ring
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hm0, h0, h1, h2⟩ := hD t hF.self_of_nhds
  have hinv : ContinuousAt (fun u : ℝ => u⁻¹) (env "c" + env "d" * t) :=
    continuousAt_inv₀ h0
  have hcf : ContinuousAt (fun u : ℝ => (env "d" * env "e" + -(env "c" * env "f")) *
      (env "d")⁻¹ + env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
        env "f" * u * (env "d")⁻¹ ≠ 0) ∧ u ≠ 0 ∧ (-1 < u⁻¹ ∧ u⁻¹ < 1) := by
    by_cases hmn : m < 0
    · have hv : (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
          env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv), eventually_ne_nhds h0,
        hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
        hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u hz h0 hu hv
      exact ⟨fun _ => hz, h0, hu, hv⟩
    · filter_upwards [eventually_ne_nhds h0, hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
        hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u h0 hu hv
      exact ⟨fun h => absurd h hmn, h0, hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2.1, hu.2.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "e" + env "f" * t) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, hlin]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals.map (·.1))
            rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs Φ "x" w) rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      field_simp

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.substs
  exact rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `artanh(c + d x)` has derivative `d / (1 - (c + d x)^2)`. -/
theorem Section07_03_05.hasDerivAt_artanh_linear {c d t : ℝ} (h1 : -1 < c + d * t) (h2 : c + d * t < 1) :
    HasDerivAt (fun w => Real.artanh (c + d * w)) (d * (1 - (c + d * t) ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t (Toolkit.hasDerivAt_real_linear c d t)
  refine h.congr_deriv ?_
  ring

/-- `artanh(1/(c + d x))` has derivative `d / (1 - (c + d x)^2)`. -/
theorem Section07_03_05.hasDerivAt_artanh_inv_linear {c d t : ℝ} (h0 : c + d * t ≠ 0)
    (h1 : -1 < (c + d * t)⁻¹) (h2 : (c + d * t)⁻¹ < 1) :
    HasDerivAt (fun w => Real.artanh (c + d * w)⁻¹) (d * (1 - (c + d * t) ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
    ((Toolkit.hasDerivAt_real_linear c d t).inv h0)
  refine h.congr_deriv ?_
  have hY : 1 - (c + d * t) ^ 2 ≠ 0 := by
    have hlt : ((c + d * t)⁻¹) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
    have hp : 0 < (c + d * t) ^ 2 := by positivity
    rw [inv_pow, inv_lt_one₀ hp] at hlt
    linarith
  have hY3 : (c + d * t) ^ 2 - 1 ≠ 0 := by intro h; apply hY; linarith
  rw [inv_pow, show (1 - ((c + d * t) ^ 2)⁻¹) = ((c + d * t) ^ 2 - 1) / (c + d * t) ^ 2 by
    field_simp]
  rw [show (1 - (c + d * t) ^ 2) = -((c + d * t) ^ 2 - 1) by ring]
  field_simp

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.conditions rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.body
    rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.integrals
  intro env hc t hF
  have hW : env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hmneg : env "m" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hf, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hj : j < -1 := by
    have : (j : ℝ) < -1 := hm ▸ hmneg
    exact_mod_cast this
  have hj0 : j < 0 := by omega
  have hj1 : j + 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.body →
      env "e" + env "f" * w ≠ 0 ∧
        (-1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1) := by
    intro w h
    simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, hj0] at h
    tauto
  obtain ⟨hL0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hLw, hw1, hw2⟩ := hD w hw
    have hq := Toolkit.one_sub_sq_ne_zero_of_mem hw1 hw2
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2, hLw,
      sub_eq_add_neg] at hq ⊢
    exact hq
  · filter_upwards [hF] with w hw
    obtain ⟨hLw, hw1, hw2⟩ := hD w hw
    simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hf, hm1, hk0,
      hw1, hw2, hLw]
  · simp only [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ (k - 1) *
        (1 - (env "c" + env "d" * t) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.result) =
        fun w => (env "e" + env "f" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * w)) ^ k *
            (env "f" * (env "m" + 1))⁻¹ +
          -env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate.body =
        (env "e" + env "f" * t) ^ j *
          (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k := by
      simp [rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Section07_03_05.hasDerivAt_artanh_linear h1 h2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (j + 1) _ (Or.inl hL0)).comp t
      (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hY := Toolkit.one_sub_sq_ne_zero_of_mem h1 h2
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k = R1
    generalize (env "e" + env "f" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ (j + 1) = P1
    generalize env "c" + env "d" * t = y at hY ⊢
    field_simp
    ring

theorem rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopyNondegenerate.conditions rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopyNondegenerate.body
    rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopyNondegenerate.result rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionListCopyNondegenerate.integrals
  exact rubi07_03_05Rule007LinearPowerTimesPowerOfLinearInArctanhOfLinearReductionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.conditions rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.body
    rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.integrals
  intro env hc t hF
  have hW : env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hmneg : env "m" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hf, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hj : j < -1 := by
    have : (j : ℝ) < -1 := hm ▸ hmneg
    exact_mod_cast this
  have hj0 : j < 0 := by omega
  have hj1 : j + 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.body →
      env "e" + env "f" * w ≠ 0 ∧ env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, hj0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hL0, h0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hLw, hw0, hw1, hw2⟩ := hD w hw
    have hq := Toolkit.one_sub_sq_ne_zero_of_inv_mem hw1 hw2
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw0, hw1, hw2, hLw,
      sub_eq_add_neg] at hq ⊢
    exact hq
  · filter_upwards [hF] with w hw
    obtain ⟨hLw, hw0, hw1, hw2⟩ := hD w hw
    simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hf, hm1, hk0,
      hw0, hw1, hw2, hLw]
  · simp only [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ (k - 1) *
        (1 - (env "c" + env "d" * t) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.result) =
        fun w => (env "e" + env "f" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * w)⁻¹) ^ k *
            (env "f" * (env "m" + 1))⁻¹ +
          -env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate.body =
        (env "e" + env "f" * t) ^ j *
          (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k := by
      simp [rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hA := ((Section07_03_05.hasDerivAt_artanh_inv_linear h0 h1 h2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (j + 1) _ (Or.inl hL0)).comp t
      (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hY := Toolkit.one_sub_sq_ne_zero_of_inv_mem h1 h2
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k = R1
    generalize (env "e" + env "f" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ (j + 1) = P1
    generalize env "c" + env "d" * t = y at hY ⊢
    field_simp
    ring

theorem rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.conditions rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.body
    rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.result rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionListCopyNondegenerate.integrals
  exact rubi07_03_05Rule008LinearPowerTimesPowerOfLinearInArccothOfLinearReductionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hrel : env "d" * env "e" = env "c" * env "f" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0))
      (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    linear_combination -hrel
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hm0, h0, h1, h2⟩ := hD t hF.self_of_nhds
  have hinv : ContinuousAt (fun u : ℝ => u⁻¹) (env "c" + env "d" * t) :=
    continuousAt_inv₀ h0
  have hcf : ContinuousAt (fun u : ℝ => env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → env "f" * u * (env "d")⁻¹ ≠ 0) ∧ u ≠ 0 ∧ (-1 < u⁻¹ ∧ u⁻¹ < 1) := by
    by_cases hmn : m < 0
    · have hv : env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv), eventually_ne_nhds h0,
        hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
        hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u hz h0 hu hv
      exact ⟨fun _ => hz, h0, hu, hv⟩
    · filter_upwards [eventually_ne_nhds h0, hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
        hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u h0 hu hv
      exact ⟨fun h => absurd h hmn, h0, hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at hu
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2.1, hu.2.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "f" * (env "c" + env "d" * t) * (env "d")⁻¹) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.substs Φ "x" w) rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp only [hlin]
      simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      field_simp

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  exact rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.2 #5: rewriting as another integral. -/
theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c + d * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #9: rewriting as another integral. -/
theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c + d * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #10: rewriting as another integral. -/
theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
      rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result
      rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh (x⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => x⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

/-- 7.3.2 #6: rewriting as another integral. -/
theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
      rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result
      rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh (x⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => x⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #9: rewriting as another integral. -/
theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.conditions
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.result
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase, Toolkit.powerOfAPlusBTimesFunction, Toolkit.powerMOfLinearEF, Toolkit.linearExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh c) p = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn UnaryOperation.arctanh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_real : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.HoldsForAllExponents .real :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_complex : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase.HoldsForAllExponents .complex :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02ConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

/-- 7.3.5 #5: rewriting as another integral. -/
theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.conditions
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c + d * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #9: rewriting as another integral. -/
theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.conditions
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c + d * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_complex : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #10: rewriting as another integral. -/
theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.conditions
      rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.result
      rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.integrals rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh (x⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => x⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_real : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_complex : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

/-- 7.3.5 #6: rewriting as another integral. -/
theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.conditions
      rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.result
      rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.integrals rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh (x⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => x⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_real : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_complex : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #9: rewriting as another integral. -/
theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase.conditions
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase.body rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase.result
      rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase, Toolkit.powerOfAPlusBTimesFunction, Toolkit.powerMOfLinearEF,
    Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh c) p = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn UnaryOperation.arctanh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase_holds_real : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase.HoldsForAllExponents .real :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase_holds_complex : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase.HoldsForAllExponents .complex :=
  rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- rubi732r3U: rewriting as the same integral. -/
theorem rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.conditions
      rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.body rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.result
      rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_real : rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_complex : rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- rubi732r4U: rewriting as the same integral. -/
theorem rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.conditions
      rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.body rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.result
      rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_real : rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_complex : rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- rubi732r11U: rewriting as the same integral. -/
theorem rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.conditions
      rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.body rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.result
      rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_real : rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_complex : rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- rubi732r12U: rewriting as the same integral. -/
theorem rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.conditions
      rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.body rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.result
      rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_real : rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_complex : rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.conditions rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.body rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.result
      rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.integrals rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .real :=
  rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .complex :=
  rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.x rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.conditions rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.body rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.result
      rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.integrals rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution .real :=
  rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution .complex :=
  rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.conditions rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.body rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.result
      rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.integrals rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .real :=
  rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .complex :=
  rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.x rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.conditions rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.body rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.result
      rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.integrals rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution .real :=
  rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution .complex :=
  rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.x rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.conditions rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.body rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.result
      rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.integrals rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 .real :=
  rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 .complex :=
  rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.x rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.conditions rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.body rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.result
      rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.integrals rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution .real :=
  rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution .complex :=
  rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_complex : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_real : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_real_integer_exponents : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real_integer_exponents : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_complex : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_real : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_real_integer_exponents : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_complex : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution, rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_real : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution, rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_real_integer_exponents : rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution, rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule010LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real_integer_exponents : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_complex : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution, rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_real : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution, rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_real_integer_exponents : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution, rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_complex_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_complex : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real_integer_exponents : rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule009LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents
