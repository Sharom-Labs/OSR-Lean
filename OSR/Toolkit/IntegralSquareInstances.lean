module

public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # Negative-base witnesses for half-integral square reductions -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Topology

def integralSquareEnv (s : String) : ℂ :=
  if s = "a" || s = "b" || s = "e" || s = "g" then 0 else if s = "p" then 3 / 2 else
  if s = "m" || s = "n" || s = "q" then 2 else if s = "n2" then 4 else 1

/-- The integrand is locally defined at a point where the original cut test fails. -/
def IntegralSquareInstance (r : CalculusRule) (cut : Expr) (t : ℂ) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P integralSquareEnv c) ∧
    (∀ᶠ u in 𝓝 t, DefinedWithPowers I P (Function.update integralSquareEnv "x" u) r.body) ∧
    evalWithPowers I P (Function.update integralSquareEnv "x" t) cut ∉ Complex.slitPlane

theorem integral_square_instance_of_defined {r : CalculusRule} {cut : Expr} {t : ℂ}
    (ha : AnalyticPowerExpression "x" r.body) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let env := integralSquareEnv
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) →
    DefinedWithPowers I P (Function.update env "x" t) r.body →
    evalWithPowers I P (Function.update env "x" t) cut ∉ Complex.slitPlane → IntegralSquareInstance r cut t := by
  intro I P env hc hd he
  exact ⟨hc, (ha.local_complex env t hd).2, he⟩

macro "integral_square_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, integralSquareEnv, reciprocalCutHeads, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
    Complex.cpow_two, Complex.I_sq, Complex.cpow_ofNat, Complex.cpow_one, Function.update])

end OSR.Toolkit
