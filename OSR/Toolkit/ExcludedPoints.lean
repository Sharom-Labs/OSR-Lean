module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Rules that leave out points

A rule with `CalculusRule.excluded` is stated for the integrand `away F es` and with its excluded points
isolated (`OSR.HeadSemantics`).

* `antiderivativeHoldsForAllExponents_excludedExpressionsNonzero` and its siblings read the statement off: it is the ordinary one with
  one more hypothesis, that near `t` every excluded expression is defined and not `0`.
* `eventually_ne_zero_linear` and `eventually_ne_zero_of_hasDerivAt` show that points are isolated:
  the zero of `a + b x` with `b ≠ 0`, and a zero with a nonzero derivative.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `a + b x` with `b ≠ 0` has no zero near `t`, except possibly `t`. -/
theorem eventually_ne_zero_linear (a : 𝕜) {b : 𝕜} (hb : b ≠ 0) (t : 𝕜) :
    ∀ᶠ v in 𝓝[≠] t, a + b * v ≠ 0 :=
  ((((hasDerivAt_id t).const_mul b).const_add a).eventually_ne (by simpa using hb)).mono
    fun _ h => by simpa using h

/-- `f` has no zero near `t`, except possibly `t`, if `f` is continuous and not `0` at `t` or has
a nonzero derivative there. -/
theorem eventually_ne_zero_of_hasDerivAt {f : 𝕜 → 𝕜} {f' t : 𝕜} (h : HasDerivAt f f' t)
    (h0 : f t = 0 → f' ≠ 0) : ∀ᶠ v in 𝓝[≠] t, f v ≠ 0 := by
  by_cases ht : f t = 0
  · exact h.eventually_ne (h0 ht)
  · exact (h.continuousAt.eventually_ne ht).filter_mono nhdsWithin_le_nhds

variable {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x : String} {cs : List Condition} {F G : Expr}
  {es : List Expr} {ints subs : List (String × Expr)}

/-- Near `t`, `F` is defined and every excluded expression is defined and not `0`. -/
def ExcludedExpressionsNonzeroNear (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜) (x : String) (t : 𝕜) (F : Expr)
    (es : List Expr) : Prop :=
  ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F ∧
    ∀ e ∈ es, DefinedWithPowers I P (Function.update env x v) e ∧
      evalWithPowers I P (Function.update env x v) e ≠ 0

theorem antiderivativeHoldsForAllExponents_excludedExpressionsNonzero :
    AntiderivativeHoldsForAllExponents I P x cs (undefinedAtZerosOf F es) G ↔
      ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜, ExcludedExpressionsNonzeroNear I P env x t F es →
        (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) G) ∧
          HasDerivAt (fun v => evalWithPowers I P (Function.update env x v) G)
            (evalWithPowers I P (Function.update env x t) F) t := by
  simp only [AntiderivativeHoldsForAllExponents, ExcludedExpressionsNonzeroNear, definedWithPowers_excludedExpressionsNonzero, evalWithPowers_excludedExpressionsNonzero]

theorem reductionHoldsForAllExponents_excludedExpressionsNonzero :
    ReductionHoldsForAllExponents I P x cs (undefinedAtZerosOf F es) G ints ↔
      ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜, ExcludedExpressionsNonzeroNear I P env x t F es →
        (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) i.2) ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ ints, HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env x t) i.2) t) →
            (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) ∧
              HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G)
                (evalWithPowers I P (Function.update env x t) F) t := by
  simp only [ReductionHoldsForAllExponents, ExcludedExpressionsNonzeroNear, definedWithPowers_excludedExpressionsNonzero, evalWithPowers_excludedExpressionsNonzero]

theorem substitutionHoldsForAllExponents_excludedExpressionsNonzero :
    SubstitutionHoldsForAllExponents I P x cs (undefinedAtZerosOf F es) G ints subs ↔
      ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜, ExcludedExpressionsNonzeroNear I P env x t F es →
        (∀ i ∈ ints, (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g →
            DefinedWithPowers I P (Function.update env x v) g) ∧
          ∀ᶠ u in 𝓝 (substitutedValueAtWithPowers I P env subs x i.1 t),
            DefinedWithPowers I P (Function.update env x u) i.2) ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ ints, HasDerivAt (Φ i.1)
            (evalWithPowers I P (Function.update env x (substitutedValueAtWithPowers I P env subs x i.1 t)) i.2)
            (substitutedValueAtWithPowers I P env subs x i.1 t)) →
            (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (ints.map (·.1)) subs Φ x v) G) ∧
              HasDerivAt (fun v => evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (ints.map (·.1)) subs Φ x v) G)
                (evalWithPowers I P (Function.update env x t) F) t := by
  simp only [SubstitutionHoldsForAllExponents, ExcludedExpressionsNonzeroNear, definedWithPowers_excludedExpressionsNonzero, evalWithPowers_excludedExpressionsNonzero]

theorem sharedIntegralReductionHoldsForAllExponents_excludedExpressionsNonzero :
    SharedIntegralReductionHoldsForAllExponents I P x cs (undefinedAtZerosOf F es) G ints ↔
      ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜, ExcludedExpressionsNonzeroNear I P env x t F es →
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ ints, HasDerivAt (Φ i.1)
            (evalWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x t) i.2) t) →
            (∀ i ∈ ints, ∀ᶠ v in 𝓝 t,
              DefinedWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) i.2) ∧
            (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) ∧
              HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G)
                (evalWithPowers I P (Function.update env x t) F) t := by
  simp only [SharedIntegralReductionHoldsForAllExponents, ExcludedExpressionsNonzeroNear, definedWithPowers_excludedExpressionsNonzero, evalWithPowers_excludedExpressionsNonzero]

end OSR.Toolkit
