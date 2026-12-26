module

public import OSR.HeadSemantics
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Real powers in a constant logarithm argument -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower Filter Topology

/-- A real power with exponent zero has value one on its intrinsic domain. -/
theorem real_pow_at_zero_order (E : HeadInterpretation ℝ) (v n : ℝ) (hn : n = 0) :
    (PowerExtension.realWithHeads E).pow v n = 1 := by
  subst n
  simpa using (InterpretationLaws.realWithHeads E).pow.pow_int v 0

/-- At `x=0`, all four affine bases are one, and `b*c-a*d=2`. -/
def zeroOrderLogEnv (denominatorWeight : Bool) (s : String) : ℝ :=
  if s = "n" ∨ s = "mn" then 0 else if s = "d" ∨ s = "i" ∨ (s = "g" ∧ denominatorWeight = true) then -1 else 1

/-- The source has a value near zero and misses only the old test `n>0`. -/
def ZeroOrderLogInstance (r old : CalculusRule) (denominatorWeight : Bool) : Prop :=
  ∀ E : HeadInterpretation ℝ,
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := zeroOrderLogEnv denominatorWeight
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
    ¬ (∀ c ∈ old.conditions, ConditionHoldsWithPowers I P env c)

macro "zero_order_log_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, zeroOrderLogEnv, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    Function.update, Real.rpow_zero])

end OSR.Toolkit
