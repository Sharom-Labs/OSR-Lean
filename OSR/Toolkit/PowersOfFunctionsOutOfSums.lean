module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.CutResultSeveral

/-!
# Moving a power of a function out of a sum, for every exponent

Lemmas for the variants of rules such as `u(x) (a F(y)^p + b F(y)^q)^n` and `(c + d x)^n / √…` that allow exponents that are not integers:

* `pos_of_noninteger_power`: over ℝ a power with an exponent that is not an integer has a value only for a positive base;
* `RootOfNonIntegerPower`: over ℝ and ℂ such a base has a square root;
* `functionsOfArgument`: the functions of `x` in a rule, chosen for a counterexample;
* `holdsForAllExponentsWithHeads_awayFromBranchCuts_rewriting_of_conditions`: a rule that rewrites the integrand, from the equality of the two integrands
  off the cuts and under the conditions of the rule.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Every function of `x` in a rule is `f name`, applied to the value of its argument. -/
def functionsOfArgument {𝕜 : Type} [AddMonoid 𝕜] (f : String → 𝕜 → 𝕜) : HeadInterpretation 𝕜 where
  head _ _ := 0
  headDefined _ _ := False
  bind _ _ _ := 0
  bindDefined _ _ _ := False
  pred _ _ _ := False
  fn name args := f name args.sum
  fnDefined _ _ := True

/-- Over ℝ, a power whose exponent is not an integer has a value only for a positive base. -/
theorem pos_of_noninteger_power {y e : ℝ} (h : 0 < y ∨ y ≠ 0 ∧ ∃ k : ℤ, e = k) (he : ¬∃ k : ℤ, e = k) : 0 < y := h.resolve_right fun h1 => he h1.2

/-- Where a power with an exponent that is not an integer has a value, so has the square root of its base. -/
def RootOfNonIntegerPower {𝕜 : Type} [RCLike 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ u p : 𝕜, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2

theorem RootOfNonIntegerPower.real : RootOfNonIntegerPower FieldInterpretation.real PowerExtension.real := fun u _ h hp =>
  (InterpretationLaws.real.root_of_pos u (pos_of_noninteger_power h hp)).1

theorem root_defined_of_mem_slitPlane {u : ℂ} (h : u ∈ Complex.slitPlane) : FieldInterpretation.complex.rootDefined u 2 :=
  InterpretationLaws.complex.root_of_half u (-2⁻¹) 0 (.inl h) (by simp)

theorem RootOfNonIntegerPower.complex : RootOfNonIntegerPower FieldInterpretation.complex PowerExtension.complex := fun _ _ h hp =>
  root_defined_of_mem_slitPlane (h.resolve_right fun h1 => hp h1.2)

/-- A rule that rewrites the integrand, where the two integrands are equal under the conditions and off the cuts. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_rewriting_of_conditions {hs : List HeadSemantics} {r : CalculusRule} {n : String} {H : Expr}
    (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ []) (hi : r.integrals = [(n, H)] ∧ r.result = .var n ∧ n ≠ r.x)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env r.conditions → ∀ t : ℂ,
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) r.body →
      (∀ e ∈ r.offCutComplex, exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) e ∈
        Complex.slitPlane) →
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) H ∧
        exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) H =
          exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x t) r.body) :
    r.HoldsForAllExponentsWithHeads hs .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_several_integrals_at_point hr hsup hthin fun E hE env hc t hF hcut => by
    obtain ⟨h1, h2⟩ := h E hE env hc t hF hcut
    rw [hi.1, hi.2.1]
    refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => ?_, hasDerivAt_const _ _, fun i hi => ?_, fun z => trivial, ?_⟩
    · simp [exprValue, Function.update_of_ne hi.2.2]
    · obtain rfl := List.mem_singleton.1 hi
      exact h1
    · simpa using h2

/-- One of `b` and `c` is positive: `b x + c x² > 0` at some `x > 0`. -/
theorem exists_pos_of_linear {b c : ℝ} (h : 0 < b ∨ 0 < c) : ∃ x : ℝ, 0 < x ∧ 0 < b * x + c * x ^ 2 := by
  rcases h with h | h
  · refine ⟨b / (|c| + 1), by positivity, ?_⟩
    have h1 : 0 < |c| + 1 := by positivity
    have h2 : b * (b / (|c| + 1)) + c * (b / (|c| + 1)) ^ 2 = (b / (|c| + 1)) ^ 2 * (|c| + 1 + c) := by field_simp
    rw [h2]
    exact mul_pos (by positivity) (by linarith [neg_abs_le c])
  · refine ⟨(|b| + 1) / c, by positivity, ?_⟩
    have h2 : b * ((|b| + 1) / c) + c * ((|b| + 1) / c) ^ 2 = (|b| + 1) / c * (b + |b| + 1) := by field_simp; ring
    rw [h2]
    exact mul_pos (by positivity) (by linarith [neg_abs_le b])

end OSR.Toolkit
