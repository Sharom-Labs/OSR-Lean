module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRules005To016
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Secant
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_10Rule007LinearPowerTimesCscPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13557
  description := "RUBI 4.5.10 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:7" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#7"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1))))) (rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.integrals[0]!).2 (rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((n:ℝ) + (-1*2)) + -1) : ℝ) = some (n - 3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (((n:ℝ) + (-1*2)) : ℝ) = some (n - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard0 := hcs (rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard0
  have bound0 : 1 < n := by nextBound guard0
  have guard1 := hcs (rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have guard2 := hcs (rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.conditions[2]!) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have bound2 : 1 < m := by nextBound guard2
  have guard3 := hcs (rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.conditions[3]!) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate])
  norm_num [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard1 : (n : ℤ) ≠ 2 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_1 : (env "c" + (env "d" * t))^(m + (-1)) = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-2)) 1 dom0)
  have power0_2 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "c" + (env "d" * t))^(m + (-2)) = W0
  have dom1 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-3)) := by nextDom
  have power1_1 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-2)) = (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-3)) * (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (-2)) = (n + (-3))+(1:ℕ) by omega)).trans (zpow_add_int (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-3)) 1 dom1)
  have power1_3 : (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^n = (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-3)) * (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-3))+(3:ℕ) by omega)).trans (zpow_add_int (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))) (n + (-3)) 3 dom1)
  try simp only [power1_1, power1_3]
  generalize (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))^(n + (-3)) = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_05_10Rule008LinearTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_10Rule005LinearPowerTimesCscSquaredReduction
  _root_.OSR.Rubi.rubi04_05_10Rule007LinearPowerTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy
  _root_.OSR.Rubi.rubi04_05_10Rule006LinearTimesCscPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.10 #7: splitting into two integrals. -/
theorem rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.body
      rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.result rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, hn1, -, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  have hb3n := hb3.mono fun x h => K.defined_add_neg_two h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  refine (((((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul hco).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb3n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add (((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hb1m.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb3n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg)).add (h1.const_mul _)).add
    (h2.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb30, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  have hsc := cscr (e + f * t) hb2.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : b * cn = z3 at *
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3
  clear hn1 hn2 hn3 hg1 hg2 hb10 hb30
  grind

theorem rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_10Rule007LinearPowerTimesCscPowerReduction_holds_complex : rubi04_05_10Rule007LinearPowerTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction, rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_10Rule007LinearPowerTimesCscPowerReduction_holds_real : rubi04_05_10Rule007LinearPowerTimesCscPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction, rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_10Rule007LinearPowerTimesCscPowerReduction_holds_real_integer_exponents : rubi04_05_10Rule007LinearPowerTimesCscPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction, rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_10Rule007LinearPowerTimesCscPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_10Rule007LinearPowerTimesCscPowerReductionNondegenerate_holds_real_integer_exponents
