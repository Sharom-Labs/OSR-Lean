module

public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # A point on the cut of a proportional quadratic base -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Topology

def proportionalPowerEnv (s : String) : ℂ :=
  if s = "b" || s = "d" || s = "f" then -1 else if s = "p" then 3 else 1

/-- At `x = 2` the proportional base is `-3`, but the source is locally defined. -/
def IntegralProportionalPowerInstance (r original : CalculusRule) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P proportionalPowerEnv c) ∧
    (∀ᶠ t in 𝓝 (2 : ℂ), DefinedWithPowers I P (Function.update proportionalPowerEnv "x" t) r.body) ∧
    ∀ cut ∈ original.offCutComplex,
      evalWithPowers I P (Function.update proportionalPowerEnv "x" 2) cut ∉ Complex.slitPlane

theorem eventually_ne_zero_proportional_power_bases :
    ∀ᶠ t : ℂ in 𝓝 2, 1 + -1 * t + t ^ 2 ≠ 0 ∧ -1 + t + -1 * t ^ 2 ≠ 0 ∧ 1 + t ≠ 0 := by
  filter_upwards [
    (show Continuous fun t : ℂ => 1 + -1 * t + t ^ 2 by fun_prop).continuousAt.eventually_ne
      (show 1 + -1 * (2 : ℂ) + 2 ^ 2 ≠ 0 by norm_num),
    (show Continuous fun t : ℂ => -1 + t + -1 * t ^ 2 by fun_prop).continuousAt.eventually_ne
      (show -1 + (2 : ℂ) + -1 * 2 ^ 2 ≠ 0 by norm_num),
    (show Continuous fun t : ℂ => 1 + t by fun_prop).continuousAt.eventually_ne
      (show 1 + (2 : ℂ) ≠ 0 by norm_num)] with t h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

macro "proportional_power_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, proportionalPowerEnv, reciprocalCutHeads, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
    Complex.cpow_two, Complex.cpow_ofNat, Complex.cpow_one, Function.update])

end OSR.Toolkit
