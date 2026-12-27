module

public import OSR.Toolkit.AnalyticPowerExpressions

@[expose] public section
noncomputable section

/-! # A downward integral shift and witnesses for quartic expansions -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower Filter Topology

/-- A negative integer shift of the order divides by an ordinary natural power.
The nonzero base is local; no inequality on the original order is required. -/
theorem pow_add_neg_nat_eq_div {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {u m : 𝕜} (hu : u ≠ 0) (k : ℕ) : P.pow u (m + -(k : 𝕜)) = P.pow u m / u ^ k := by
  rw [K.pow_eq_pow_mul_of_eq_add_nat hu m (m + -(k : 𝕜)) k (by ring)]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hu)).symm

def quarticExpansionEnv (s : String) : ℂ := if s = "m" || s = "p" || s = "q" then 0 else 1

/-- A local sample, with all source orders zero and all scalar coefficients one. -/
def QuarticExpansionInstance (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) quarticExpansionEnv c) ∧
    ∀ᶠ t in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none)
      (Function.update quarticExpansionEnv "x" t) r.body

theorem quartic_expansion_instance_of_defined {r : CalculusRule}
    (hb : AnalyticPowerExpression "x" r.body)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) quarticExpansionEnv c)
    (hd : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none)
      (PowerExtension.complexWithHeads HeadInterpretation.none) (Function.update quarticExpansionEnv "x" 1) r.body) :
    QuarticExpansionInstance r :=
  ⟨hc, (hb.local_complex quarticExpansionEnv 1 hd).2⟩

macro "quartic_expansion_values" " [" v:Lean.Parser.Tactic.simpLemma "," b:Lean.Parser.Tactic.simpLemma ","
    r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $b, $r, quarticExpansionEnv, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, Complex.cpow_neg, Complex.cpow_zero, Complex.cpow_two, Complex.cpow_ofNat,
    Complex.one_cpow, Function.update] <;> first | exact ⟨0, by norm_num⟩ | exact ⟨1, by norm_num⟩ |
      exact ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩ | tauto)

end OSR.Toolkit
