module

public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # Witnesses for rescaled bases at integral orders -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Topology

def integralRescaledBaseEnv (neg : List String) (s : String) : ℂ :=
  if neg.contains s then -1 else 1

/-- At `x = 2` the source is locally defined, but the old cut test fails. -/
def IntegralRescaledBaseInstance (r original : CalculusRule) (neg : List String) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  let env := integralRescaledBaseEnv neg
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ t in 𝓝 (2 : ℂ), DefinedWithPowers I P (Function.update env "x" t) r.body) ∧
    ∀ cut ∈ original.offCutComplex, evalWithPowers I P (Function.update env "x" 2) cut ∉ Complex.slitPlane

theorem integral_rescaled_base_instance_of_defined {r original : CalculusRule} {neg : List String}
    (ha : AnalyticPowerExpression "x" r.body) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let env := integralRescaledBaseEnv neg
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) →
    DefinedWithPowers I P (Function.update env "x" 2) r.body →
    (∀ cut ∈ original.offCutComplex, evalWithPowers I P (Function.update env "x" 2) cut ∉ Complex.slitPlane) →
    IntegralRescaledBaseInstance r original neg := by
  intro I P env hc hd he
  exact ⟨hc, (ha.local_complex env 2 hd).2, he⟩

macro "integral_rescaled_base_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, integralRescaledBaseEnv, reciprocalCutHeads, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
    Complex.cpow_two, Complex.cpow_ofNat, Complex.cpow_one, Function.update])

end OSR.Toolkit
