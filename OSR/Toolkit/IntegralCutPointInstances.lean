module

public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # Points covered by integral-order rules but not by their old cuts -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Topology

def integralQuarticEnv (s : String) : ℂ :=
  if s = "b" then -2 else if s = "e" then -1 else 1

def integralXEnv (_ : String) : ℂ := 1

/-- At `t` the source is locally defined, but the specified old cut test fails. -/
def IntegralCutPointInstance (r : CalculusRule) (cut : Expr) (env : String → ℂ) (t : ℂ) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ u in 𝓝 t, DefinedWithPowers I P (Function.update env "x" u) (undefinedAtZerosOf r.body r.excluded)) ∧
    evalWithPowers I P (Function.update env "x" t) cut ∉ Complex.slitPlane

theorem integral_cut_point_instance_of_defined {r : CalculusRule} {cut : Expr} {env : String → ℂ} {t : ℂ}
    (ha : AnalyticPowerExpression "x" (undefinedAtZerosOf r.body r.excluded)) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) →
    DefinedWithPowers I P (Function.update env "x" t) (undefinedAtZerosOf r.body r.excluded) →
    evalWithPowers I P (Function.update env "x" t) cut ∉ Complex.slitPlane →
    IntegralCutPointInstance r cut env t := by
  intro I P hc hd he
  exact ⟨hc, (ha.local_complex env t hd).2, he⟩

macro "integral_cut_point_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, integralQuarticEnv, integralXEnv, reciprocalCutHeads, undefinedAtZerosOf, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
    Complex.cpow_two, Complex.cpow_ofNat, Complex.cpow_one, Function.update])

end OSR.Toolkit
