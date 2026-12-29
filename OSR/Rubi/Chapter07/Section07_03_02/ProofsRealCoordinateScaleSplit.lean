module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules013To022
public import OSR.Toolkit.RealArbitraryScaleSplit

@[expose] public section
noncomputable section

/-! # Real coordinate scale splits for the two inverse hyperbolic weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def inverseHyperbolicScaleWeight (exterior : Bool) : Expr :=
  let y := Expr.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.app1 .arctanh (if exterior then .pow y (.int (-1)) else y)))) (.var "p")

def inverseHyperbolicScaleChart (exterior : Bool) : Condition :=
  .pred ⟨"osr1", "above"⟩ "x"
    (.args [.app2 .add (.var "x") (.app2 .mul (.int 0) (inverseHyperbolicScaleWeight exterior)), .int 0]) (.args [])

private theorem inverse_hyperbolic_scale_chart (E : HeadInterpretation ℝ)
    (hE : E.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    (exterior : Bool) (env : String → ℝ) (x : ℝ)
    (h : ConditionHolds (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (inverseHyperbolicScaleChart exterior))
    (hW : TermIsDefined (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" x) (inverseHyperbolicScaleWeight exterior)) : 0 < x := by
  obtain ⟨-, -, h⟩ := h
  have hW' := ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hW
  obtain ⟨r, hr, H⟩ := (hE _ _).1 h x ⟨trivial, trivial, hW'⟩ trivial
  have e : x = r := by simpa [evalWithPowers] using H
  rwa [e]

/-- The written split accepts any defined order when both scale and coordinate are positive. -/
def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit : CalculusRule := { rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with
  id := "integration.rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:17"
  offCutComplex := []
  conditions := realArbitraryScaleSplitConditions "d" (some (inverseHyperbolicScaleChart false)) }

def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit.heads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit .real := by
  refine ⟨by simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit.heads, AllHeadsHaveMeaning, Heads.differByPositiveReal], fun E hE => ?_⟩
  exact real_arbitrary_scale_split_holds E "d" (by decide) (by decide) (inverseHyperbolicScaleWeight false)
    (some (inverseHyperbolicScaleChart false))
    (inverse_hyperbolic_scale_chart E (hE Heads.differByPositiveReal (by simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit.heads]) _ rfl) false)

/-- The written split accepts any defined order when both scale and coordinate are positive. -/
def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit : CalculusRule := { rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting with
  id := "integration.rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:18"
  offCutComplex := []
  conditions := realArbitraryScaleSplitConditions "d" (some (inverseHyperbolicScaleChart true)) }

def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit.heads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit .real := by
  refine ⟨by simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit.heads, AllHeadsHaveMeaning, Heads.differByPositiveReal], fun E hE => ?_⟩
  exact real_arbitrary_scale_split_holds E "d" (by decide) (by decide) (inverseHyperbolicScaleWeight true)
    (some (inverseHyperbolicScaleChart true))
    (inverse_hyperbolic_scale_chart E (hE Heads.differByPositiveReal (by simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit.heads]) _ rfl) true)

def sampleScaleEnv (exterior : Bool) (s : String) : ℝ :=
  if s = "m" then 7 / 10 else if s = "p" ∨ s = "n" then 1 else
  if s = "a" then 4 else if s = "d" then 2 else if s = "c" then (if exterior then 3 else 3 / 10) else 1

def sampleScaleHead : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 3 / 10, fnDefined := fun _ _ => True }

/-- A nonintegral split order is valid on the positive coordinate chart. -/
theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation sampleScaleHead
    let P := PowerExtension.realWithHeads sampleScaleHead
    let ρ := sampleScaleEnv false
    let R := rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P ρ c) ∧ DefinedWithPowers I P ρ R.body := by
  simp only [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithDefinedSplit, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting,
    realArbitraryScaleSplitConditions, Option.elim, List.cons_append, List.nil_append, sampleScaleEnv, sampleScaleHead, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.closed]
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, sampleScaleEnv, Real.one_rpow]
  constructor
  · left; right
    intro j hj
    have he := (intValue?_eq_some_iff _ _).1 hj
    have hj₀ : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < (j : ℝ) by linarith)
    have hj₁ : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
    omega
  · left
    rw [Real.artanh_eq_half_log (by constructor <;> norm_num)]
    have h := Real.log_pos (show (1 : ℝ) < (1 + 3 / 10) / (1 - 3 / 10) by norm_num)
    linarith


/-- A nonintegral split order is valid on the positive coordinate chart. -/
theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit_instance_real :
    let I := FieldInterpretation.real.withHeadInterpretation sampleScaleHead
    let P := PowerExtension.realWithHeads sampleScaleHead
    let ρ := sampleScaleEnv true
    let R := rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P ρ c) ∧ DefinedWithPowers I P ρ R.body := by
  simp only [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithDefinedSplit, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting,
    realArbitraryScaleSplitConditions, Option.elim, List.cons_append, List.nil_append, sampleScaleEnv, sampleScaleHead, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.closed]
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, sampleScaleEnv, Real.one_rpow]
  constructor
  · left; right
    intro j hj
    have he := (intValue?_eq_some_iff _ _).1 hj
    have hj₀ : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < (j : ℝ) by linarith)
    have hj₁ : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
    omega
  · left
    rw [Real.artanh_eq_half_log (by constructor <;> norm_num)]
    have h := Real.log_pos (show (1 : ℝ) < (1 + 1 / 3) / (1 - 1 / 3) by norm_num)
    linarith


end OSR.Rubi
