module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios

@[expose] public section

/-! # Flatten nested real powers without raising a negative base to a noninteger -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem abs_rpow_flatten {a v m n : ℝ} (hn : 0 < a * v ^ m)
    (hm : 0 < v ∨ v ≠ 0 ∧ ∃ j : ℤ, m = j) :
    (a * v ^ m) ^ n = |a| ^ n * |v| ^ (m * n) := by
  have hv : |v ^ m| = |v| ^ m := by
    rcases hm with h | ⟨h, j, rfl⟩
    · rw [abs_of_pos h, abs_of_pos (Real.rpow_pos_of_pos h _)]
    · rw [Real.rpow_intCast, Real.rpow_intCast, abs_zpow]
  rw [← abs_of_pos hn, abs_mul, hv, Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _),
    Real.rpow_mul (abs_nonneg _)]

/-- Flatten the nested power using the absolute value of the inner function. -/
def rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting with
    id := "integration.rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm"
    result := .app2 .mul (.pow (.app1 .abs (.var "a")) (.var "n")) (.var "I1")
    integrals := [("I1", (.pow (.app1 .abs (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "p") (.var "n"))))] }

def rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = d = p = 1`, `c = x = 0`, `n = 1/2`, and `F`, `ff` identically `1`, with `k` identically `0`. -/
theorem rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm_holds_real : rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm.HoldsForAllExponentsWithHeads rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t _ => ?_
  have hn : ¬ ∃ j : ℤ, env "n" = j := by
    simpa only [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm, rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, exprValue, Iff.not,
      FieldInterpretation.toInt?_eq, Int.cast_ofNat] using hc.1.2
  have ha : env "a" ≠ 0 := by
    simpa only [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm, rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
      true_and, and_true, Int.cast_zero] using hc.2.2.2.1
  refine ⟨|env "a"| ^ env "n", .of_forall fun x h => ?_⟩
  simp only [rubi04_07_05Rule013PowerOfFunctionOfLinearRewritingAbsoluteValueForm, rubi04_07_05Rule013PowerOfFunctionOfLinearRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_one, Bool.and_self, IsEmpty.forall_iff, forall_const] at h ⊢
  let v : ℝ := I.ext.fn "F" [env "c" + env "d" * x]
  obtain ⟨⟨hv, hm⟩, hpos⟩ := h
  have hpos' : 0 < env "a" * v ^ env "p" := hpos.resolve_right (fun q => hn q.2)
  have hv0 : 0 < |v| := abs_pos.2 (ne_zero_of_rpow_defined hm)
  have he := abs_rpow_flatten (n := env "n") hpos' hm
  refine ⟨⟨⟨hv, trivial⟩, .inl hv0⟩, ⟨trivial, .inl (abs_pos.2 ha)⟩, rfl, ?_⟩
  change |env "a"| ^ env "n" * (|v| ^ (env "p" * env "n")) = (env "a" * v ^ env "p") ^ env "n"
  rw [he]

/-- Flatten the nested power using the absolute value of the inner function. -/
def rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting with
    id := "integration.rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm"
    result := .app2 .mul (.pow (.app1 .abs (.var "a")) (.var "n")) (.var "I1")
    integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "p") (.var "n"))))] }

def rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = d = p = 1`, `c = x = 0`, `n = 1/2`, and `F`, `ff`, `u` identically `1`, with `k` identically `0`. -/
theorem rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm_holds_real : rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm.HoldsForAllExponentsWithHeads rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t _ => ?_
  have hn : ¬ ∃ j : ℤ, env "n" = j := by
    simpa only [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm, rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, exprValue, Iff.not,
      FieldInterpretation.toInt?_eq, Int.cast_ofNat] using hc.1.2
  have ha : env "a" ≠ 0 := by
    simpa only [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm, rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
      true_and, and_true, Int.cast_zero] using hc.2.2.2.1
  refine ⟨|env "a"| ^ env "n", .of_forall fun x h => ?_⟩
  simp only [rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewritingAbsoluteValueForm, rubi04_07_05Rule068FunctionTimesPowerOfFunctionOfLinearRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_one, Bool.and_self, IsEmpty.forall_iff, forall_const] at h ⊢
  let v : ℝ := I.ext.fn "F" [env "c" + env "d" * x]
  obtain ⟨⟨hv, hm⟩, hpos⟩ := h.2
  have hpos' : 0 < env "a" * v ^ env "p" := hpos.resolve_right (fun q => hn q.2)
  have hv0 : 0 < |v| := abs_pos.2 (ne_zero_of_rpow_defined hm)
  have he := abs_rpow_flatten (n := env "n") hpos' hm
  refine ⟨⟨h.1, ⟨⟨hv, trivial⟩, .inl hv0⟩⟩, ⟨trivial, .inl (abs_pos.2 ha)⟩, rfl, ?_⟩
  change |env "a"| ^ env "n" * (I.ext.fn "u" [x] * |v| ^ (env "p" * env "n")) = I.ext.fn "u" [x] * ((env "a" * v ^ env "p") ^ env "n")
  rw [he]; ring

/-- Flatten the nested power using the absolute value of the inner function. -/
def rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting with
    id := "integration.rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm"
    result := .app2 .mul (.int 1) (.var "I1")
    integrals := [("I1", .app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.var "m") (.var "p"))))] }

def rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `m = 2`, `p = 1/4`, `x = 0`, and `v`, `u` identically `1`, with `k` identically `0`. -/
theorem rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm_holds_real : rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm.HoldsForAllExponentsWithHeads rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t _ => ?_
  have hn : ¬ ∃ j : ℤ, env "p" = j := by
    simpa only [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm, rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, exprValue, Iff.not,
      FieldInterpretation.toInt?_eq, Int.cast_ofNat] using hc.1.2
  refine ⟨1, .of_forall fun x h => ?_⟩
  simp only [rubi04_07_05Rule080FunctionTimesFunctionPowerRewritingAbsoluteValueForm, rubi04_07_05Rule080FunctionTimesFunctionPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_one, Bool.and_self, IsEmpty.forall_iff, forall_const] at h ⊢
  let v : ℝ := I.ext.fn "v" [x]
  obtain ⟨⟨hv, hm⟩, hpos⟩ := h.2
  have hpos' : 0 < v ^ env "m" := hpos.resolve_right (fun q => hn q.2)
  have hv0 : 0 < |v| := abs_pos.2 (ne_zero_of_rpow_defined hm)
  have he := abs_rpow_flatten (n := env "p") (a := 1) (by simpa only [one_mul] using hpos') hm
  simp only [one_mul, abs_one, Real.one_rpow] at he

  refine ⟨⟨h.1, ⟨⟨hv, trivial⟩, .inl hv0⟩⟩, ?_⟩
  change (1 : ℝ) * (I.ext.fn "u" [x] * |v| ^ (env "m" * env "p")) = I.ext.fn "u" [x] * ((v ^ env "m") ^ env "p")
  rw [he, one_mul]

end OSR.Rubi
