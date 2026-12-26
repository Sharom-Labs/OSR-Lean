module

public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # Witnesses on the cut of a product of two bases -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Topology

def combinedProductEnv (neg s : String) : ℂ :=
  if s = neg then -1 else if s = "n" then (if neg = "f" then 3 else 2) else
  if s = "n2" then (if neg = "f2" then 1 else 4) else
  if s = "m" || s = "p" || s = "q" || s = "r" then 3 else 1

/-- A locally defined integrand at a point on the old cut. -/
def IntegralCombinedProductInstance (r : CalculusRule) (cut : Expr) (neg : String) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  let env := combinedProductEnv neg
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ t in 𝓝 (2 : ℂ), DefinedWithPowers I P (Function.update env "x" t) r.body) ∧
    evalWithPowers I P (Function.update env "x" 2) cut ∉ Complex.slitPlane

theorem integral_combined_product_instance_of_defined {r : CalculusRule} {cut : Expr} {neg : String}
    (ha : AnalyticPowerExpression "x" r.body) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let env := combinedProductEnv neg
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) →
    DefinedWithPowers I P (Function.update env "x" 2) r.body →
    evalWithPowers I P (Function.update env "x" 2) cut ∉ Complex.slitPlane → IntegralCombinedProductInstance r cut neg := by
  intro I P env hc hd he
  exact ⟨hc, (ha.local_complex env 2 hd).2, he⟩

macro "combined_product_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, combinedProductEnv, reciprocalCutHeads, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
    Complex.cpow_two, Complex.cpow_ofNat, Complex.cpow_one, Function.update])

end OSR.Toolkit
