module

public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.PowerWeight

@[expose] public section

/-!
# Substitutions with a locally constant factor

`InterpretationLaws.substitution_holds_of_logarithmic_derivative` is `InterpretationLaws.rewriting_holds_of_equal_logarithmic_derivatives` for a rule `∫ F dx = C (∫ H dy)[y = g(x)]`: the logarithmic
derivative of the factor `C` is zero, and `C H(g(x)) g'(x)` is the integrand.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- **A substitution with a locally constant factor.** `H` needs a value at `g(x)` only, if the
integrand or `g'(x)` is not zero. -/
theorem InterpretationLaws.substitution_holds_of_logarithmic_derivative {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {cs : List Condition} {F F' C H g : Expr} {n : String} {zs : List (Expr × Expr)}
    (hB : RestrictedIntegrandHasValueAndPowers I P cs F F' zs) (l g' : Expr) (hl : symbolicLogarithmicDerivative C = some l)
    (hg : symbolicDerivative "x" [] g = some g') (hn : (decide (n ≠ "x") && containsNoIntegral [n] C) = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
      (∀ z ∈ zs, P.powDefined (exprValue I P (Function.update env "x" x) z.1)
        (exprValue I P (Function.update env "x" x) z.2)) →
        (TermIsDefined I P (Function.update env "x" x) g ∧ IsDifferentiableTerm I P "x" (Function.update env "x" x) g ∧
          IsDifferentiableExponentialTerm I P "x" (Function.update env "x" x) g) ∧
        TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" x) g)) H ∧
        ExpressionHasLogarithmicDerivative I P (Function.update env "x" x) C ∧
        exprValue I P (Function.update env "x" x) l = 0 ∧
        exprValue I P (Function.update env "x" x) C *
          (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" x) g)) H *
            exprValue I P (Function.update env "x" x) g') = exprValue I P (Function.update env "x" x) F ∧
        (exprValue I P (Function.update env "x" x) F ≠ 0 ∨ exprValue I P (Function.update env "x" x) g' ≠ 0 ∨
          ∀ᶠ w in 𝓝 (exprValue I P (Function.update env "x" x) g),
            TermIsDefined I P (Function.update env "x" w) H)) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul C (.var n)) [(n, H)] [(n, g)] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  have h1 := hF.eventually_nhds.mono fun v hv =>
    have hb := hB env hc v hv
    h env hc v hb.1 hb.2.2
  have h0 := h1.self_of_nhds
  have hd : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => exprValue I P (Function.update env "x" v) g)
      (exprValue I P (Function.update env "x" v) g') v := h1.mono fun v hv => by
    have := (L.hasDerivAt_symbolicDerivative (holes := []) env (fun _ _ => 0) v (Function.update_self ..)
      (fun n hn _ => Function.update_of_ne hn _ _) (by simp) g g' hg hv.1.1 hv.1.2.1 hv.1.2.2).1
    simpa only [assignmentWithIntegralValues, List.not_mem_nil, ite_false] using this
  have hC : ∀ᶠ v in 𝓝 t, exprValue I P (Function.update env "x" v) C =
      exprValue I P (Function.update env "x" t) C :=
    eventually_const_of_hasDerivAt_zero (h1.mono fun v hv => by
      obtain ⟨-, h6⟩ := hasLogarithmicDerivativeAsLeftFactorAt_symbolicLogarithmicDerivative L C l hl hv.2.2.1
      have := h6.deriv
      rw [hv.2.2.2.1, zero_mul] at this
      simpa only [Function.update_idem, Function.update_self] using this)
  refine ⟨fun v => exprValue I P (Function.update env "x" v) g, exprValue I P (Function.update env "x" t) g',
    exprValue I P (Function.update env "x" t) C, hd.self_of_nhds, h1.mono fun v hv => hv.1.1,
    fun _ => rfl, ?_, ?_, ?_⟩
  · have key : exprValue I P (Function.update env "x" t) g' ≠ 0 →
        ∀ᶠ w in 𝓝 (exprValue I P (Function.update env "x" t) g), TermIsDefined I P (Function.update env "x" w) H :=
        fun h2 =>
      hM _ _ t (hd.mono fun v hv => hv.differentiableAt) hd.self_of_nhds h2
        (mem_map.2 (h1.mono fun v hv => hv.2.1))
    rcases h0.2.2.2.2.2 with h2 | h2 | h2
    · exact key fun h3 => h2 (by rw [← h0.2.2.2.2.1, h3, mul_zero, mul_zero])
    · exact key h2
    · exact h2
  · rw [(hB env hc t hF).2.1]
    exact h0.2.2.2.2.1.symm
  · filter_upwards [h1, hC] with v hv hv' Φ
    obtain ⟨h5, -⟩ := hasLogarithmicDerivativeAsLeftFactorAt_symbolicLogarithmicDerivative L C l hl hv.2.2.1
    have e1 := L.evalWithPowers_mul_integral_variable hn env
      (fun k _ => Φ k (exprValue I P (Function.update env "x" v) g)) v
    refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (e1.2 h5), ?_⟩
    rw [← hv', ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    exact e1.1

/-- Away from the zeros of `ps`, in every interpretation. -/
theorem InterpretationLaws.restrictedIntegrandHasValueAndPowers_away_from_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (cs : List Condition) (F : Expr) (ps : List Expr) :
    RestrictedIntegrandHasValueAndPowers I P cs F (undefinedAtZerosOf F ps) (ps.map fun p => (p, .int 0)) := by
  intro env _ x hF
  have h1 := fun v => definedWithPowers_excludedExpressionsNonzero I P (Function.update env "x" v) F ps
  refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((h1 v).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1, ?_, ?_⟩
  · rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_excludedExpressionsNonzero]
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := (((h1 x).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2 p hp).2
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at this
    have := L.pow.int_defined _ 0 this
    simpa [exprValue] using this

/-- The zeros of `e` are isolated, if the derivative `e'` is not zero there. -/
theorem InterpretationLaws.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F e : Expr} (e' : Expr) (he : symbolicDerivative "x" [] e = some e')
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜, TermIsDefined I P (Function.update env "x" x) F →
      TermIsDefined I P (Function.update env "x" x) e ∧ IsDifferentiableTerm I P "x" (Function.update env "x" x) e ∧
        IsDifferentiableExponentialTerm I P "x" (Function.update env "x" x) e ∧
        (exprValue I P (Function.update env "x" x) e = 0 → exprValue I P (Function.update env "x" x) e' ≠ 0)) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F [e] := by
  intro env hc t hF e₁ h₁
  obtain rfl := List.mem_singleton.1 h₁
  obtain ⟨h2, h3, h4, h5⟩ := h env (L.allConditionsHold_of_conditions hc) t
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds)
  obtain ⟨h6, h7⟩ := L.hasDerivAt_symbolicDerivative (holes := []) env (fun _ _ => 0) t (Function.update_self ..)
    (fun n hn _ => Function.update_of_ne hn _ _) (by simp) e₁ e' he h2 h3 h4
  simp only [assignmentWithIntegralValues, List.not_mem_nil, ite_false] at h6 h7
  have h8 : ∀ᶠ v in 𝓝[≠] t, exprValue I P (Function.update env "x" v) e₁ ≠ 0 := by
    by_cases h0 : exprValue I P (Function.update env "x" t) e₁ = 0
    · simpa [h0] using h6.eventually_ne (c := 0) (h5 h0)
    · exact nhdsWithin_le_nhds (h6.continuousAt.eventually_ne h0)
  filter_upwards [h8, nhdsWithin_le_nhds h7] with v hv hv'
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv', by rwa [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]⟩

/-- The zeros of `e` are isolated, if they are zeros of an expression whose zeros are. -/
theorem InterpretationLaws.isolated_of_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {cs : List Condition} {F e w : Expr} (hw : ExcludedPointsAreIsolatedForAllExponents I P "x" cs F [w])
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜, TermIsDefined I P (Function.update env "x" x) F →
      TermIsDefined I P (Function.update env "x" x) e ∧ (exprValue I P (Function.update env "x" x) e = 0 →
        exprValue I P (Function.update env "x" x) w = 0)) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F [e] := by
  intro env hc t hF e₁ h₁
  obtain rfl := List.mem_singleton.1 h₁
  filter_upwards [hw env hc t hF w (List.mem_singleton_self _), nhdsWithin_le_nhds hF] with v h2 h3
  obtain ⟨h4, h5⟩ := h env (L.allConditionsHold_of_conditions hc) v ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h3)
  refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h4, fun h6 => h2.2 ?_⟩
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h6 ⊢
  exact h5 h6

/-- A substitution rule that leaves out the zeros of `p`. -/
theorem holdsForAllExponentsWithHeads_substitution_away_from_zeros {hs : List HeadSemantics} {r : CalculusRule} {p : Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.excluded = [p])
    (h : ∀ {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}, InterpretationLaws I P → NonzeroDerivativeMapsAreOpen 𝕜 →
      ExcludedPointsAreIsolatedForAllExponents I P "x" r.conditions r.body [p] ∧
        SubstitutionHoldsForAllExponents I P "x" r.conditions (undefinedAtZerosOf r.body [p]) r.result r.integrals
          r.substs) :
    (AllHeadsHaveMeaning HeadSemantics.real hs → r.offCutReal = [] → CalculusRule.HoldsForAllExponentsWithHeads hs r .real) ∧
      (AllHeadsHaveMeaning HeadSemantics.complex hs → r.offCutComplex = [] → CalculusRule.HoldsForAllExponentsWithHeads hs r .complex) := by
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨fun hsup h4 => ⟨hsup, fun E _ => ?_⟩, fun hsup h4 => ⟨hsup, fun E _ => ?_⟩⟩
  · rw [h4]
    simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, h1, h2, h3]
    exact h (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real
  · rw [h4]
    simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, h1, h2, h3]
    exact h (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex

/-- `holdsForAllExponentsWithHeads_reduction_off_branch_cuts` for a rule with a substitution. -/
theorem holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded {hs : List HeadSemantics} {r : CalculusRule} {e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = [])
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions r.body (e :: es))
    (h : ∀ E : HeadInterpretation ℂ, SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      r.conditions (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body (e :: es)) []) r.result r.integrals r.substs) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  have := h E
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
  exact this

end OSR.Toolkit
