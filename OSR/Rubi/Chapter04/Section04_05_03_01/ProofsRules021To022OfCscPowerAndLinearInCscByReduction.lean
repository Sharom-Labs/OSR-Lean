module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules001To019WithPowersOfCsc
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Secant
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "n")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.var "f") (.var "n")) (.int 0)]
  priority := 13560
  description := "RUBI 4.5.3.1 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):22" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#22"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1)))) (rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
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
  have guard0 := hcs (rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard3 := hcs (rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3
  have bound3 : n < -1 := by nextBound guard3
  have guard4 := hcs (rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.conditions[4]!) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have positive2 : 0 < m := by
    exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  have aNZ : env "a" ≠ 0 := by
    intro ha
    simp [ha] at guard1
    simp [ha, guard1] at guard0
  have bNZ : env "b" ≠ 0 := by
    intro hb
    simp [hb] at guard1
    simp [hb, guard1] at guard0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_03_01Rule027PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_03_01Rule015CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule006CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule002TwoFactorsOfLinearInCscTimesCscPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.3.1 #22: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.conditions
      rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.body
      rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.result rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, -, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hg1 hg2 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hg1 hg2 hb20 hb40
    grind

theorem rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_real : rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_complex : rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy_holds_complex : rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy, rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy_holds_real : rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy, rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "n")) (.int 0))]
    (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy, rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents
