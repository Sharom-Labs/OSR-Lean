module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # A zero-order power has the identity as a primitive -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- The source keeps its intrinsic domain, including the base's definedness tests. -/
theorem zero_power_identity {K : Type} [RCLike K] {I : FieldInterpretation K}
    {P : PowerExtension I} (L : InterpretationLaws I P) {A : Expr} {q : String} (hq : "x" ≠ q) :
    AntiderivativeHoldsForAllExponents I P "x" [.eq (.var q) (.int 0)] (.pow A (.var q)) (.var "x") := by
  intro env hc t _
  have hz := (hc (.eq (.var q) (.int 0)) (by simp)).2.2
  change env q = (0 : ℤ) at hz
  simp only [Int.cast_zero] at hz
  refine ⟨Filter.Eventually.of_forall (fun _ => trivial), ?_⟩
  simp only [evalWithPowers, Function.update_of_ne hq.symm, Function.update_self, hz]
  have h (a : K) : P.pow a 0 = 1 := by simpa only [Int.cast_zero, zpow_zero] using L.pow.pow_int a 0
  simpa only [h] using (hasDerivAt_id' t)

/-- A real witness has a locally defined source and fails an original parameter test. -/
def ZeroPowerRealPoint (r old : CalculusRule) (env : String → ℝ) (t : ℝ) : Prop :=
  ∀ E : HeadInterpretation ℝ,
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ x : ℝ in nhds t, DefinedWithPowers I P (Function.update env "x" x) r.body) ∧
    ¬ (∀ c ∈ old.conditions, ConditionHoldsWithPowers I P env c)

macro "zero_power_real_values" " [" v:ident "," old:ident "," e:ident "]" : tactic => `(tactic|
  norm_num [$v:ident, $old:ident, $e:ident, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    Function.update, Real.rpow_one, Real.rpow_zero])

end OSR.Toolkit
