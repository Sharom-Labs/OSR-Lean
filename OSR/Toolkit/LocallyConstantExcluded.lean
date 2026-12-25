module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section

/-!
# A locally constant factor, away from the zeros of a new denominator

The new integral can have a denominator that the integrand does not have. The rule leaves its
zeros out (`CalculusRule.excluded`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Each expression in `ps` has a nonzero derivative at its zeros. -/
def SimpleZeros {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (cs : List Condition) (F : Expr) (ps : List Expr) : Prop :=
  ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) → ∀ e ∈ ps, ∃ (f : 𝕜 → 𝕜) (f' : 𝕜),
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) e ∧
        exprValue I P (Function.update env "x" v) e = f v) ∧ HasDerivAt f f' t ∧ (f t = 0 → f' ≠ 0)

theorem SimpleZeros.excluded_point_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {cs : List Condition} {F : Expr} {ps : List Expr} (h : SimpleZeros I P cs F ps) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F ps := by
  intro env hc t hF e he
  obtain ⟨f, f', h1, h2, h3⟩ := h env (L.allConditionsHold_of_conditions_with_heads hc) t
    (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv) e he
  filter_upwards [nhdsWithin_le_nhds h1, eventually_ne_zero_of_hasDerivAt h2 h3] with v hv h0
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.1, by rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, hv.2]; exact h0⟩

/-- `a + b xⁿ` has simple zeros for `a ≠ 0`, `b ≠ 0`, and `n ≠ 0`. -/
theorem exists_hasDerivAt_add_mul_pow_ne_zero_at_zero {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {a b n t : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0) (h : P.powDefined t n) :
    ∃ f' : 𝕜, HasDerivAt (fun v => a + b * P.pow v n) f' t ∧
      (a + b * P.pow t n = 0 → f' ≠ 0) := by
  refine ⟨_, ((L.pow.deriv t n h).const_mul b).const_add a, fun _ => ?_⟩
  have h0 := L.pow.ne_zero _ _ h
  obtain ⟨h1, -⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n - 1) h h (by push_cast; ring)
  exact mul_ne_zero hb (mul_ne_zero hn (L.pow_ne h1))

/-- **A rule with the branch cuts `es` and the zeros of `ps` left out.** -/
theorem holdsForAllExponentsWithHeads_reduction_off_cuts_and_zeros {hs : List HeadSemantics} {r : CalculusRule} {e p : Expr} {es ps : List Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = p :: ps)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions r.body (e :: es))
    (hex : ∀ E : HeadInterpretation ℂ, SimpleZeros (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.conditions r.body (p :: ps))
    (h : ∀ E : HeadInterpretation ℂ, ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body (e :: es)) (p :: ps)) r.result r.integrals) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
  refine ⟨fun env hc t hF => ?_, h E⟩
  exact (hex E).excluded_point_isolated (InterpretationLaws.complexWithHeads E) env hc t
    (hF.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1)

end OSR.Toolkit
