module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Sine
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 12880
  description := "RUBI 4.1.10 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:29" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#29"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1)))) (rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard2 := hcs (rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have bound2 : 0 < m := by exact_mod_cast guard2
  have guard3 := hcs (rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-1)) := by grind -ring
  have power0_1 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-1)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "c" + (env "d" * t))^(m + (-1)) = W0
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I3", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "n"),
    .gt (.int (-2)) (.var "n"),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13389
  description := "RUBI 4.1.10 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:30" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#30"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.Holds .real := by
  refine three_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals[0]!).2 (rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals[1]!).2 (rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals[2]!).2 (.app2 .mul (.var "a") (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard0 := hcs (rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard0
  have guard2 := hcs (rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have bound2 : n < -2 := by exact_mod_cast guard2
  have guard4 := hcs (rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions[4]!) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have bound4 : 0 < m := by exact_mod_cast guard4
  have guard5 := hcs (rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions[5]!) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-1)) := by grind -ring
  have power0_1 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-1)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "c" + (env "d" * t))^(m + (-1)) = W0
  have dom1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power1_1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(n + (1)) = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^n * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^n = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.10 #31: rewriting as the same integral. -/
theorem rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated.conditions
      rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated.body rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated.result
      rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_10Rule035LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_10Rule036LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_10Rule036LinearPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_10Rule036LinearPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_10Rule036LinearPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_10Rule037LinearPowerTimesPowerOfLinearInCosUnevaluated_holds_real : rubi04_01_10Rule037LinearPowerTimesPowerOfLinearInCosUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_10Rule037LinearPowerTimesPowerOfLinearInCosUnevaluated_holds_complex : rubi04_01_10Rule037LinearPowerTimesPowerOfLinearInCosUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy.conditions rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy.body
        rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy.result rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e,
      env "f" = f at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d * x) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H6) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1) (r := (c + d * x) ^ k1 *
      (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1 * 1) (r := (c + d * x) ^ k1 *
      (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : a + b * I.sin (e + f * x) ≠ 0 := fun h => H7 (by
      linear_combination (a + b * I.sin (e + f * x)) * h)
  have hn2 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp3.1, hn2⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (H5) (H1)) (hn2)⟩, H1⟩,
      mul_ne_zero (H5) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((c + d * x) ^ k1 * b ^ 2)) / ((a - b) * (a + b) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn4 : a - b ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn6 : a + b ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize (c + d * x) ^ k1 = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : a ^ 2 + -1 * b ^ 2 = D2 at *
  generalize eD3 : a + b * X2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy_holds_real : rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy_holds_complex : rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy, rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction, rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction])
      have h2 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents
