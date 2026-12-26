module

public import OSR.Toolkit.ReciprocalCutInstances

@[expose] public section
noncomputable section

/-! # Witnesses for the two cuts of a factored base -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Topology

def factoredProductEnv (s : String) : ℂ :=
  if s = "a" || s = "e" then -1 else if s = "b" then 0 else
  if s = "n" then 2 else if s = "n2" then 4 else
  if s = "p" || s = "q" || s = "m" || s = "r" then 3 else 1

/-- The source is locally defined where both discarded cut tests fail. -/
def IntegralFactoredProductInstance (r original : CalculusRule) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  let env := factoredProductEnv
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    (∀ᶠ t in 𝓝 (2 : ℂ), DefinedWithPowers I P (Function.update env "x" t) r.body) ∧
    ∀ cut ∈ original.offCutComplex, evalWithPowers I P (Function.update env "x" 2) cut ∉ Complex.slitPlane

/-- Nonzero bases in the arithmetic part of the sample integrands. -/
theorem eventually_ne_zero_factored_product_bases (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝 2, t ≠ 0 ∧ 1 + -(t ^ n) ≠ 0 ∧ -1 + t ^ (2 * n) ≠ 0 := by
  have hn₂ : (2 : ℝ) < 2 ^ (2 * n) := by
    simpa only [pow_one] using (show (2 : ℝ) ^ 1 < 2 ^ (2 * n) from pow_lt_pow_right₀ (by norm_num) (by omega))
  have hn₁ : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn
  have h₁ : (1 : ℂ) + -(2 ^ n) ≠ 0 := by
    intro h
    have hr : (1 : ℝ) + -(2 ^ n) = 0 := by exact_mod_cast h
    linarith
  have h₂ : (-1 : ℂ) + 2 ^ (2 * n) ≠ 0 := by
    intro h
    have hr : (-1 : ℝ) + 2 ^ (2 * n) = 0 := by exact_mod_cast h
    linarith
  filter_upwards [isOpen_ne.mem_nhds (show (2 : ℂ) ≠ 0 by norm_num),
    (show Continuous fun t : ℂ => 1 + -(t ^ n) by fun_prop).continuousAt.eventually_ne h₁,
    (show Continuous fun t : ℂ => -1 + t ^ (2 * n) by fun_prop).continuousAt.eventually_ne h₂] with t h₀ ha hb
  exact ⟨h₀, ha, hb⟩

macro "factored_product_values" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, factoredProductEnv, reciprocalCutHeads, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
    Complex.cpow_two, Complex.cpow_ofNat, Complex.cpow_one, Function.update])

end OSR.Toolkit
