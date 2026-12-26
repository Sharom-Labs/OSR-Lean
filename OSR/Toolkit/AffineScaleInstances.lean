module

public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # Instances on the cut of a scaled affine base -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

def affineScaleEnv (mode s : String) : ℂ :=
  if s = "m" || s = "n" || s = "p" then 3 else
    if s = mode then (if s = "a" then 3 else -1) else 1

/-- At `x = 2` the original cut excludes a point in the variant's open domain. -/
def AffineScaleInstance (r : CalculusRule) (cut : Expr) (mode : String) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  let env := affineScaleEnv mode
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ t in 𝓝 (2 : ℂ), DefinedWithPowers I P (Function.update env "x" t) r.body) ∧
    evalWithPowers I P (Function.update env "x" 2) cut ∉ Complex.slitPlane

/-- Arithmetic source bodies have open definedness at every defined point. -/
theorem affine_scale_instance_of_defined {r : CalculusRule} {cut : Expr} {mode : String}
    (ha : AnalyticPowerExpression "x" r.body) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let env := affineScaleEnv mode
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) →
    DefinedWithPowers I P (Function.update env "x" 2) r.body →
    evalWithPowers I P (Function.update env "x" 2) cut ∉ Complex.slitPlane → AffineScaleInstance r cut mode := by
  intro I P env hc hd he
  exact ⟨hc, (ha.local_complex env 2 hd).2, he⟩

macro "affine_scale_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, affineScaleEnv, reciprocalCutHeads, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
    Complex.cpow_two, Complex.cpow_ofNat, Complex.cpow_one, Function.update])

end OSR.Toolkit
