module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Rotate a real sine–cosine power while preserving its arbitrary weight

Rule 78, in contrast, is a driver instruction to apply `TrigSimplify` to an arbitrary
integrand. It specifies neither a particular input family nor a replacement expression
or fixed denotation for that procedure. There is no separate real integration rule to restore.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RealWeightedPhase

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def sub := Expr.app2 .sub
def a := Expr.var "a"
def b := Expr.var "b"
def z := add (.var "c") (mul (.var "d") (.var "x"))
def ratio := div b a
def amplitude := mul a (Expr.app2 .root (add (.int 1) (.pow ratio (.int 2))) (.int 2))
def shifted := mul amplitude (.app1 .cos (sub z (.app1 .arctan ratio)))
def u := Expr.fn "u" (.args [.var "x"])
def rule : CalculusRule :=
  { rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewritingRealPhase"
    integrals := [("I1", mul u (.pow shifted (.var "n")))]
    description := "Rotate the weighted real power into a single cosine with signed amplitude"
    conditions := [.ne a (.int 0)] }

private theorem phase_identity {a b z : ℝ} (ha : a ≠ 0) :
    a * √(1 + (b/a)^2) * Real.cos (z-Real.arctan (b/a)) = a * Real.cos z + b * Real.sin z := by
  rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
  have hr : 0 < √(1 + (b/a)^2) := by positivity
  field_simp [ha, hr.ne']

private theorem holds (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" rule.conditions rule.body rule.result rule.integrals := by
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rule, amplitude, ratio, shifted, u, z, RealWeightedPhase.add, RealWeightedPhase.mul, RealWeightedPhase.div,
    RealWeightedPhase.sub, RealWeightedPhase.a, RealWeightedPhase.b,
    rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting, assignmentWithIntegrals,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    realWithHeads_pow, pow_defined_iff_real, Real.rpow_two, intValue_real_two] at hc hF ⊢
  rw [phase_identity hc]
  refine ⟨⟨hF.1, ⟨⟨hc, by positivity⟩, hc⟩, hF.2⟩, Or.inl rfl⟩

end RealWeightedPhase

/-- Retain the arbitrary multiplier and rotate the real trigonometric power. -/
def rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewritingRealPhase : CalculusRule := RealWeightedPhase.rule

def rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads : List HeadSemantics := []

theorem rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewritingRealPhase_holds_real :
    rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewritingRealPhase.HoldsForAllExponentsWithHeads
      rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads .real :=
  ⟨by simp [rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewritingRealPhase.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedPhase.holds E⟩

/-- With `u(v) = 1`, `a=b=d=n=1` and `c=0`, the real input has derivative 1 at zero. -/
private theorem weighted_phase_instance :
    HasDerivAt (fun v : ℝ => 1 * (Real.cos v + Real.sin v)) 1 0 := by
  simpa using ((Real.hasDerivAt_cos 0).add (Real.hasDerivAt_sin 0)).const_mul (1 : ℝ)

end OSR.Rubi
