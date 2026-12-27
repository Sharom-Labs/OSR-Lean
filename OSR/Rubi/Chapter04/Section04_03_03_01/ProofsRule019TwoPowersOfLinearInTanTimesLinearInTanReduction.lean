module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B")))) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d")))))) (.app2 .add (.var "n") (.int 1))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d")))) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "n"),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 18657
  description := "RUBI 4.3.3.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):18" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#18"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  have guard0 := hcs (rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate])
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard0
  have guard1 := hcs (rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate])
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard1
  have guard2 := hcs (rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate])
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard2
  have guard3 := hcs (rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate])
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard3
  have bound3 : 1 < m := by nextBound guard3
  have guard4 := hcs (rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.conditions[4]!) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate])
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard4
  have bound4 : n < -1 := by nextBound guard4
  have guard7 := hcs (rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.conditions[7]!) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate])
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard7
  have h0 := hF.self_of_nhds
  norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_1 : (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
  have power0_2 : (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "a" + (env "b" * (Real.tan (env "e" + (env "f" * t)))))^(m + (-2)) = W0
  have dom1 : (env "c" + (env "d" * (Real.tan (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by nextDom
  have power1_1 : (env "c" + (env "d" * (Real.tan (env "e" + (env "f" * t)))))^(n + (1)) = (env "c" + (env "d" * (Real.tan (env "e" + (env "f" * t)))))^n * (env "c" + (env "d" * (Real.tan (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * (Real.tan (env "e" + (env "f" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * (Real.tan (env "e" + (env "f" * t))))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "c" + (env "d" * (Real.tan (env "e" + (env "f" * t)))))^n = W1
  have hc : Real.cos (env "e" + (env "f" * t)) ≠ 0 := by assumption
  have secant : (Real.cos (env "e" + (env "f" * t)) ^ 2)⁻¹ = 1 + (Real.tan (env "e" + (env "f" * t)))^2 := by
    rw [← one_div]
    apply (div_eq_iff (pow_ne_zero 2 hc)).mpr
    exact (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
  simp only [secant]
  generalize Real.tan (env "e" + (env "f" * t)) = Y at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_03_01Rule005PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion
  _root_.OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.3.1 #18: lowering `m` by 2 and raising `n` by 1. -/
theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.conditions
      rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.body
      rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.result rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_one _ hb40, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb20 hb40
  grind

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_real : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_complex : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy_holds_complex : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h3 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy_holds_real : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h3 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy_holds_real_integer_exponents : rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy, rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h3 := h (.or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n")))) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopyNondegenerate_holds_real_integer_exponents
