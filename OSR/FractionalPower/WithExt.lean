module

public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics

@[expose] public section

/-!
# The power toolkit for rules with heads

`CalculusRule.HoldsForAllExponentsWithHeads` reads a rule in `FieldInterpretation.real.withExt E` and `FieldInterpretation.complex.withExt E`.  The
powers there are those of `FieldInterpretation.real` and `FieldInterpretation.complex`, so the properties in `PowerDerivativeLaws`
carry over, and a proof written from `PowerDerivativeLaws` also serves rules that use heads.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

theorem PowerDerivativeLaws.realWithHeads (E : HeadInterpretation ℝ) :
    PowerDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) :=
  ⟨real.ne_zero, real.int_defined, real.shift_defined,
    real.pow_add_int, real.pow_int, real.deriv,
    real.defined_nhds⟩

theorem PowerDerivativeLaws.complexWithHeads (E : HeadInterpretation ℂ) :
    PowerDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) :=
  ⟨complex.ne_zero, complex.int_defined, complex.shift_defined,
    complex.pow_add_int, complex.pow_int, complex.deriv,
    complex.defined_nhds⟩

/-! ### Refuting a rule in an interpretation with heads -/

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x : String}
  {cs : List Condition} {F G : Expr}

/-- A rule fails where its integrand is defined near `t` and its result is not defined at `t`. -/
theorem not_antiderivativeHoldsForAllExponents_of_result_not_defined (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F)
    (hG : ¬ DefinedWithPowers I P (Function.update env x t) G) : ¬ AntiderivativeHoldsForAllExponents I P x cs F G :=
  fun h => hG (h env hc t hF).1.self_of_nhds

/-- The same for a rule with one residual integral `n`, whatever antiderivative it takes. -/
theorem not_reductionHoldsForAllExponents_of_result_not_defined {n : String} {e : Expr} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F)
    (hG : ∀ Φ : String → 𝕜 → 𝕜, ¬ DefinedWithPowers I P (assignmentWithIntegralValues env [n] Φ x t) G) :
    ¬ ReductionHoldsForAllExponents I P x cs F G [(n, e)] := fun h => by
  refine hG _ (((h env hc t hF).2 (fun _ v => v * evalWithPowers I P (Function.update env x t) e) ?_).1
    |>.self_of_nhds)
  simpa using (hasDerivAt_id t).mul_const (evalWithPowers I P (Function.update env x t) e)

end OSR.FractionalPower
