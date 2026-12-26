module

public import OSR.Heads.Polynomial
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.SubstitutionDomain

/-!
# Rules with a polynomial `Pq` whose only head is `PolyQ`

* `dom_of_isPolynomial_real`: such a `Pq` has a value everywhere;
* `holdsForAllExponentsWithHeads_substitution_covers_of_admits`: a real substitution rule with cuts, where that is needed;
* `polynomialsEqualOne`, `substitutionHolds_of_isPolynomial_complex`: the constant 1 as `Pq`, to refute a rule over ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Every function is the constant 1, and `PolyQ` has its registered meaning. -/
def polynomialsEqualOne (𝕜 : Type) [Field 𝕜] : HeadInterpretation 𝕜 :=
  { functionsEqualOne 𝕜 with
    pred := fun _ fs _ => match fs with
      | [f] => Heads.IsPolynomialFunction f
      | _ => False }

/-- The constant 1 is a polynomial. -/
theorem isPolynomialFunction_one {𝕜 : Type} [Field 𝕜] {dom : 𝕜 → Prop} (h : ∀ v, dom v) : Heads.IsPolynomialFunction (⟨fun _ => 1, dom⟩ : PartialFunction 𝕜) :=
  ⟨1, fun v => ⟨h v, by simp⟩⟩

/-- The condition `PolyQ[Pq, x]` holds when every function is 1. -/
theorem conditionHoldsWithPowers_isPolynomial_one (env : String → ℂ) :
    ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation (polynomialsEqualOne ℂ)) (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)) env
      (.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) := by
  read_rule
  exact ⟨⟨0, trivial⟩, isPolynomialFunction_one fun _ => trivial⟩

/-- A complex substitution rule that uses only `PolyQ` and has no cuts, for functions equal to 1. -/
theorem substitutionHolds_of_isPolynomial_complex {r : CalculusRule} (hr : r.shape = .antiderivSubst ∧ r.excluded = [] ∧ r.offCutComplex = [])
    (h : r.HoldsForAllExponentsWithHeads [Heads.isPolynomial] .complex) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation (polynomialsEqualOne ℂ)) (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ))
      r.x r.conditions r.body r.result r.integrals r.substs := by
  have h4 := h.2 (polynomialsEqualOne ℂ) (by
    intro k hk m hm
    obtain rfl := List.mem_singleton.1 hk
    obtain rfl := Option.some.inj hm
    exact fun _ _ => .rfl)
  rw [hr.2.2] at h4
  simpa only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.2.1, CalculusRule.HoldsForIntegrandWithPowers, hr.1] using h4

/-- `holdsForAllExponentsWithHeads_substitution_covers` for a rule whose conditions need the meaning of its heads. -/
theorem holdsForAllExponentsWithHeads_substitution_covers_of_admits {hs : List HeadSemantics} {r : CalculusRule} {e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.offCutReal = e :: es ∧ r.excluded = []) (hsup : AllHeadsHaveMeaning HeadSemantics.real hs)
    (hcov : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" r.conditions r.body (e :: es))
    (h : ∀ E : HeadInterpretation ℝ, SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      r.conditions (undefinedOnBranchCutsOf r.body (e :: es)) r.result r.integrals r.substs) :
    CalculusRule.HoldsForAllExponentsWithHeads hs r .real := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hcov E hE, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, h1, h2, h4]
  exact h E

/-- A function for which `PolyQ` holds is defined everywhere. -/
theorem dom_of_isPolynomial_real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.isPolynomial]) {f : PartialFunction ℝ}
    (h : E.pred ⟨"rubi1", "PolyQ"⟩ [f] []) (v : ℝ) : f.dom v := by
  obtain ⟨p, hp⟩ := (hE _ (List.mem_singleton_self _) _ rfl [f] []).1 h
  exact (hp v).1

end OSR.Toolkit
