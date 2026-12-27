module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules051To100WithFunctionsInPlaceOfConstants
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Rotate a real trigonometric power of an arbitrary function -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RealFunctionPhase

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def a := Expr.var "a"
def b := Expr.var "b"
def z := Expr.fn "v" (.args [.var "x"])
def ratio := div a b
def amplitude := mul b (Expr.app2 .root (add (.int 1) (.pow ratio (.int 2))) (.int 2))
def shifted := mul amplitude (.app1 .sin (add z (.app1 .arctan ratio)))
def u := Expr.fn "u" (.args [.var "x"])
def rule : CalculusRule :=
  { rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables with
    id := "integration.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariablesRealPhase"
    integrals := [("I1", mul u (.pow shifted (.var "n")))]
    description := "Rotate the weighted real power into a single sine with signed amplitude"
    conditions := [.ne b (.int 0)] }

private theorem phase_identity {a b z : ℝ} (hb : b ≠ 0) :
    b * √(1 + (a/b)^2) * Real.sin (z+Real.arctan (a/b)) = a * Real.cos z + b * Real.sin z := by
  rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan]
  have hr : 0 < √(1 + (a/b)^2) := by positivity
  field_simp [hb, hr.ne']
  ring

private theorem holds (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" rule.conditions rule.body rule.result rule.integrals := by
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rule, amplitude, ratio, shifted, u, z, RealFunctionPhase.add, RealFunctionPhase.mul, RealFunctionPhase.div,
    RealFunctionPhase.a, RealFunctionPhase.b,
    rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables, assignmentWithIntegrals,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    realWithHeads_pow, pow_defined_iff_real, Real.rpow_two, intValue_real_two] at hc hF ⊢
  rw [phase_identity hc]
  obtain ⟨hu, hv, hp⟩ := hF
  refine ⟨⟨hu, ⟨⟨hc, by positivity⟩, hv, hc⟩, hp⟩, Or.inl rfl⟩

end RealFunctionPhase

/-- Retain the arbitrary multiplier and rotate the real trigonometric power. -/
def rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariablesRealPhase : CalculusRule := RealFunctionPhase.rule

def rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariablesRealPhase.heads : List HeadSemantics := []

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariablesRealPhase_holds_real :
    rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariablesRealPhase.HoldsForAllExponentsWithHeads
      rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariablesRealPhase.heads .real :=
  ⟨by simp [rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariablesRealPhase.heads, AllHeadsHaveMeaning],
    fun E _ => RealFunctionPhase.holds E⟩

/-- With `u(x) = 1`, `v(x) = x`, and `a=b=n=1`, the real input has derivative 1 at zero. -/
private theorem arbitrary_function_phase_instance :
    HasDerivAt (fun v : ℝ => 1 * (Real.cos v + Real.sin v)) 1 0 := by
  simpa using ((Real.hasDerivAt_cos 0).add (Real.hasDerivAt_sin 0)).const_mul (1 : ℝ)

end OSR.Rubi
