module

public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # Witnesses for scaled powers with an integral order -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

def integralScaleEnv (mode s : String) : ℂ :=
  if s = "m" || s = "p" || s = "q" then 3 else if s = "n" || s = "r" then 2 else
  if s = "b" && mode = "log" then 0 else
  if s = mode || (s = "d" && mode = "logPolynomial") then -1 else 1

/-- The instance is locally in the integrand domain and on the old cut. -/
def IntegralScaleInstance (r : CalculusRule) (cut : Expr) (mode : String) (x₀ : ℂ) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  let env := integralScaleEnv mode
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ t in 𝓝 x₀, DefinedWithPowers I P (Function.update env "x" t) r.body) ∧
    evalWithPowers I P (Function.update env "x" x₀) cut ∉ Complex.slitPlane

/-- For arithmetic expressions a pointwise witness provides local definedness. -/
theorem integral_scale_instance_of_defined {r : CalculusRule} {cut : Expr} {mode : String} {x₀ : ℂ}
    (ha : AnalyticPowerExpression "x" r.body) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let env := integralScaleEnv mode
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) →
    DefinedWithPowers I P (Function.update env "x" x₀) r.body →
    evalWithPowers I P (Function.update env "x" x₀) cut ∉ Complex.slitPlane → IntegralScaleInstance r cut mode x₀ := by
  intro I P env hc hd he
  exact ⟨hc, (ha.local_complex env x₀ hd).2, he⟩

macro "integral_scale_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, integralScaleEnv, reciprocalCutHeads, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
    Complex.cpow_two, Complex.cpow_ofNat, Complex.cpow_one, Function.update])

end OSR.Toolkit
