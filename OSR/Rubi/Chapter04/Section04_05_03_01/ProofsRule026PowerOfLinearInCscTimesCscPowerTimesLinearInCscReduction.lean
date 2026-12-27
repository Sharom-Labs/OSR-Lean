module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules001To019WithPowersOfCsc
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Secant
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int 0)]
  priority := 13509
  description := "RUBI 4.5.3.1 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):26" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#26"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + (-1*1)) + -1) : ℝ) = some (n - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + (-1*1)) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have guard2 := hcs (rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.conditions[2]!) (by simp [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard2
  have bound2 : 1 < n := by nextBound guard2
  have guard3 := hcs (rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.conditions[3]!) (by simp [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard3

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  repeat' casesm* _ ∧ _
  have bNZ : env "b" ≠ 0 := by
    intro hb
    simp [hb] at guard1
    simp [hb, guard1] at guard0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-2)) := by nextDom
  have power1_1 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-1)) = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-2)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (-1)) = (n + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-2)) 1 dom1)
  have power1_2 : (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-2)) * (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-2)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "d" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-2)) = W1
  by_cases boundaryCase : m = 0
  · norm_num [boundaryCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
    have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
        (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-1)) 1 dom0)
    try simp only [power0_1]
    generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) = W0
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

/-- 4.5.3.1 #26: lowering `n` by 1. -/
theorem rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.conditions
      rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.body
      rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.result rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4m.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : m + n = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz2 hz4
    clear hn1 hn2 hn3 hg1 hb20 hb40
    grind
  · field_simp
    subst hw1 hw2 hz2 hz4
    clear hn1 hn2 hn3 hg1 hb20 hb40
    grind

theorem rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

end OSR.Rubi
