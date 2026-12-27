module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B")))) (.var "d")))) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "c")) (.var "d")) (.app2 .mul (.var "B") (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "d") (.int 2))))))))) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.var "n") (.int 2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 13114
  description := "RUBI 4.1.3.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):24" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#24"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx9 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  have guard0 := hcs (rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard0
  have guard1 := hcs (rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard1
  have guard2 := hcs (rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard2
  have guard3 := hcs (rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[3]!) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard3
  have bound3 : 1 < m := by exact_mod_cast guard3
  have guard4 := hcs (rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[4]!) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard4
  have bound4 : n < -1 := by exact_mod_cast guard4
  have guard5 := hcs (rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions[5]!) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power0_1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
  have power0_2 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) = W0
  have dom1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power1_1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^(n + (1)) = (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n * (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_03_01Rule021PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule006SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.3.1 #24: lowering `m` by 2 and raising `n` by 1. -/
theorem rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.body
      rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReduction` where the denominators of the result are not zero. -/
def rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate : CalculusRule := {rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReduction with
  id := rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))
      (.int 0)]}

theorem rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.conditions rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.body
        rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.result rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, H3, Ho1, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero
      (H6) (H9)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * B * b * (a * d * n + a * d + b * c * m - b * c + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x)))) / (d * (m + n + 1) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction, rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction, rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_real_integer_exponents : rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction, rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents
