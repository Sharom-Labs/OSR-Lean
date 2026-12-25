module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To085
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Secant
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13514
  description := "RUBI 4.5.1.2 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:23" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#23"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.var "m")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[2]!) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard4 := hcs (rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions[4]!) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have intGuard1 : (m + n : ℤ) = 0 := by exact_mod_cast guard1
  have positive2 : 0 < m := by
    exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
  by_cases boundaryCase : m = 1
  · have hnCase : n = -1 := by omega
    norm_num [boundaryCase, hnCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
    have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
        (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
    have power0_2 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^2 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
        (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
    try simp only [power0_1, power0_2]
    generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) = W0
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13758
  description := "RUBI 4.5.1.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:7" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#7"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "m") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have guard1 := hcs (rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard1
  have guard3 := hcs (rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.conditions[3]!) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard3
  have positive1 : 0 < m := by
    exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  by_cases boundaryCase : m = 1
  · norm_num [boundaryCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
    have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
        (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
    have power0_2 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^2 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
        (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
    try simp only [power0_1, power0_2]
    generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) = W0
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))),
    ("I2", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13757
  description := "RUBI 4.5.1.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:1" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#1"

/-- integration.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13563
  description := "RUBI 4.5.1.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:2" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#2"

/-- integration.rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13356
  description := "RUBI 4.5.1.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:3" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#3"

/-- integration.rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 13512
  description := "RUBI 4.5.1.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:4" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#4"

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

theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.conditions rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.body
    rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.result rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have en1 : intValue? (env "n" + 1) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, RealFunctions.csc] at h
    tauto
  have hs0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkn, RealFunctions.csc, hd, hD w hw]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, en1, RealFunctions.csc, hd, hD w hw]
  · filter_upwards with w
    simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1")
        ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkn, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (n + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, en1, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.result) =
        fun w => env "a" * Φ "I1" w + env "b" * (env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) *
          (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n := by
      simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, eval, FieldInterpretation.real, hkn, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hK : env "d" * (Real.sin (env "e" + env "f" * t))⁻¹ ≠ 0 :=
      mul_ne_zero hd (inv_ne_zero hs0)
    rw [zpow_add_one₀ hK]
    generalize (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ n = P
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hK ⊢
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.conditions rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.body
    rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.result rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).1]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards with w
    simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.result) =
        fun w => (env "b")⁻¹ * Φ "I1" w + -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.body =
        ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.conditions rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.body
    rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.result rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
  have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_three, RealFunctions.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards [hF] with w hw
    simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb, hf, (hD w hw).1]
  · simp only [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.result) =
        fun w => -Real.cot (env "e" + env "f" * w) * (env "b" * env "f")⁻¹ +
          -(env "a" * (env "b")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.body =
        ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 3 *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_three, RealFunctions.csc]
    rw [hfun, hEF]
    refine (((Toolkit.hasDerivAt_real_cot_linear hs0).neg.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.conditions rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.body
    rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.result rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "d" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
    simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc, hs]
      exact fun h' => (h (by omega)).1
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc, hs]
      exact fun h' => (h h').1
  · filter_upwards with w
    simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m +
        1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "a" ^ 2 + env "b" ^ 2 * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.result) =
        fun w => 2 * env "a" * env "b" * (env "d")⁻¹ * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
            (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m := by
      simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add hΦ2').congr_deriv ?_
    have e1 : (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hs0 := (hD t hF.self_of_nhds).1
    rw [e1]
    generalize (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = Q
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 ⊢
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4512r10` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #10: raising `m` by 1. -/
theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hi1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r25` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #25: raising `m` by 1. -/
theorem rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r11` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #11: raising `m` by 1. -/
theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r13` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction with
    id := rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #13: raising `m` by 1. -/
theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.body
        rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r24` with the condition `f ≠ 0`. -/
def rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #24: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, ho1, hi1, hn1⟩ := hcs
  have hv2 : n = -m := by linear_combination he2
  subst hv2
  clear he2
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (-m + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (-m + (-1)) = P.pow
    (d * I.fn UnaryOperation.csc (e + f * t)) (-m) / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 (-m) (-m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (-m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (-m) = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.2 #1: splitting into two integrals. -/
theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.conditions
      rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.body
      rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.result rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_real : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_complex : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

omit [CharZero 𝕜] in
/-- 4.5.1.2 #2: splitting into two integrals. -/
theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.conditions
      rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.body
      rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.result rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_real : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_complex : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.1.2 #7: lowering `m` by 1. -/
theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz2
    clear hn1 hn2 hb20
    grind
  · field_simp
    subst hz2
    clear hn1 hn2 hb20
    grind

theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- 4.5.1.2 #23: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
      rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, -, -, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2m.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hg1 hb20 hb40
    grind
  · field_simp
    subst hz2 hz4
    clear hn1 hn2 hg1 hb20 hb40
    grind

theorem rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.conditions rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.body
        rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.result rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨H5, H5, H5, H6⟩, ⟨H3, H3⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_real : rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_complex : rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.HoldsForAllExponents .complex :=
    rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.conditions rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.body
        rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.result rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨H5, H5, H6⟩, ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), mul_ne_zero (H3) (H1)⟩, H3⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H4)) rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((1) / b) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H4)) ?_
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.fn .cot (e + f * x) = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_real : rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.HoldsForAllExponents .real :=
    rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_complex : rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.body)
      rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 =
        ((k1 : 𝕜) - 1) * f * I.root (a + b * I.fn .csc (e + f * x)) 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) ((L.root_ne_zero H8 H6))
  have hn3 : b * (2 * ((k1 : 𝕜) / 2) + -1 * 1) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + -1 * 1) = ((k1 : 𝕜) - 1) * b by (field_simp <;> ring)]
    exact mul_ne_zero (hn1) (H2)
  refine ⟨⟨⟨H9, H8⟩, H9, hp1.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), H9, hp1.1⟩, ⟨H9, H8⟩,
      hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => H6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * b * (a *
      (k1 : 𝕜) + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H5)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a *
      (k1 : 𝕜) - 2 * a - b * I.fn .csc (e + f * x) * (k1 : 𝕜) + b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * b * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc
      (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a *
      (k1 : 𝕜) - 2 * a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - 3 * b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * b * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H6)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) - 1 = 2 * ((k1 : 𝕜) / 2) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.heads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.heads rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_01_02Rule017SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.body)
      rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H5 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp <;> ring), h, zero_mul])
  have hn2 : f * ((k1 : 𝕜) / 2) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2) * I.root (a + b * I.fn .csc (e + f * x)) 2 = (f * (k1 : 𝕜) * I.root
        (a + b * I.fn .csc (e + f * x)) 2) / (2) by
        (generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H3) (hn1)) ((L.root_ne_zero H9 H7))) (by norm_num)
  refine ⟨⟨⟨H10, H9⟩, H10, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H10, H11⟩, ⟨H10, H9⟩,
      hn2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl, fun _ => H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * a * (a *
      (k1 : 𝕜) + 2 * a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) + b * I.fn .csc (e + f * x)))) /
      ((k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a * I.fn .csc
      (e + f * x) * (k1 : 𝕜) + a * I.fn .csc (e + f * x) - b * (k1 : 𝕜))) / (b * (k1 : 𝕜) * I.root
      (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.fn .csc
      (e + f * x) * (a * (k1 : 𝕜) + a + b * I.fn .csc (e + f * x) * (k1 : 𝕜))) / (b *
      (k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H7)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.heads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.heads rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_01_02Rule019SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.body)
      rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.result rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7, H8⟩ := hF
  have hn1 : f * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root (a + b * I.fn .csc
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (H1) ((L.root_ne_zero H8 H5))
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), ⟨H7, H8⟩, hn1⟩, fun _ => FunctionHasDerivativeAt.cot L.fn
      (L.fn.cot_of _ (L.fn.csc_ne _ H4)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H7 rfl, fun _ => H5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b * (2 * a + b * I.fn .csc (e + f * x))) / (I.root (a + b * I.fn .csc
      (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H4)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-I.fn .csc (e + f * x)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H5)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.heads rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.heads rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.conditions rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.body rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.result
        rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule008CscOverLinearInCscClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule008CscOverLinearInCscClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 : f * (b + a * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show f * (b + a * I.fn .csc (e + f * x)) = f * (a * I.fn .csc (e + f * x) + b) by ring]
    exact mul_ne_zero (H1) ((fun h => mul_ne_zero H2 H6 (by
        linear_combination (1) * b * h + 1 * hq1)))
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), H5, hn1⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H4)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b) / (a * I.fn .csc (e + f * x) + b) ^ 2) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H4)) ?_
  refine eq_of_eq_add_mul_sub ((-(I.fn .csc (e + f * x) * (I.fn .csc (e + f * x) - 1) * (I.fn .csc
      (e + f * x) + 1))) / ((a + b * I.fn .csc (e + f * x)) * (a * I.fn .csc
      (e + f * x) + b) ^ 2)) hq1 ?_
  have hn2 : b + a * I.fn .csc (e + f * x) ≠ 0 := fun h => (fun h => mul_ne_zero H2 H6
      (by linear_combination (1) * b * h + 1 * hq1))
    (show a * I.fn .csc (e + f * x) + b = 0 by linear_combination h)
  rw [show a * I.fn .csc (e + f * x) + b = b + a * I.fn .csc (e + f * x) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.fn .cot (e + f * x) = X2 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_real : rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.HoldsForAllExponents .real :=
    (rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_complex : rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.HoldsForAllExponents .complex :=
    (rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.body)
      rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.result rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hn2 : f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
        (e + f * x)) 2 = f * I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero H8 H6))) (H11)
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), ⟨⟨H9, H8⟩, H9, H10⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl,
      ⟨fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => H6⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl,
      fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((a ^ 2) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root
      (d * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H5)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (d * I.fn .csc
      (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((I.fn .csc (e + f * x) ^ 2) / (I.root (a + b * I.fn .csc
      (e + f * x)) 2 * I.root (d * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc
      (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H6)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.heads rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.heads rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm
    .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_05_01_02Rule018SqrtOfLinearInCscOverSqrtCscClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion_holds_complex : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion_holds_real : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion_holds_complex : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion_holds_real : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion, rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction_holds_real_integer_exponents : rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h1 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule024PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule025PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_real_integer_exponents : rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy, rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate]) (by simp)
    rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy, rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents
