module

public import OSR.Toolkit.AffineQuadraticResonance
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # Aligned linear numerators

The same proportionality to `Q′` proves the shifted-power primitive and
the reduction to the logarithmic derivative. The coefficient comes from
the quadratic term when it is nonzero and from the linear term otherwise.
-/

namespace OSR.Toolkit.AlignedQuadraticNumerator

open OSR.Calculus OSR.FractionalPower OSR.Toolkit.CenteredPowerPrimitive
  OSR.Toolkit.AffineQuadraticResonance

abbrev alignment : Condition := .eq (add (mul timesTwoC d) (mul (mul (z (-1)) b) e)) (z 0)
abbrev affineWeight := mul d (.pow b (z (-1)))
abbrev alignedAtMinusOne : List Condition := [alignment, .eq p (z (-1)), .ne c (z 0)]
abbrev affineAtMinusOne : List Condition := [.eq e (z 0), .eq c (z 0), .eq p (z (-1)), .ne b (z 0)]
abbrev alignedAtShiftableOrder : List Condition := [alignment, .ne (add p (z 1)) (z 0), .ne c (z 0)]
abbrev shiftedPrimitive := mul (mul logWeight (.pow (add p (z 1)) (z (-1)))) (.pow quad (add p (z 1)))

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem log_derivative_reduction (law : InterpretationLaws I P) {cs : List Condition} {W : Expr}
    (hW : isConstantCoefficient "x" [] W = true) (hHole : containsNoIntegral ["I1"] W = true)
    (hChart : ∀ env, AllConditionsHold I P env cs → ∀ t,
      env "p" = -1 ∧ TermIsDefined I P (Function.update env "x" t) W ∧
        affineValue (env "d") (env "e") t = exprValue I P (Function.update env "x" t) W *
          quadraticSlope (env "b") (env "c") t) :
    ReductionHoldsForAllExponents I P "x" cs linearNumeratorBody
      (mul W (v "I1")) [("I1", logarithmicDerivative)] := by
  refine law.reduction_holds_of_factor_derivative_zero ⟨by decide, hHole⟩ fun env hc t ht => ?_
  obtain ⟨hp, hw, ha⟩ := hChart env hc t
  let Q := quadraticValue (env "a") (env "b") (env "c")
  have hQ : P.powDefined (Q t) (env "p") := by
    simpa [Q, quadraticValue, exprValue, Function.update] using ht.self_of_nhds.2.2.2
  have hn := law.pow.ne_zero _ _ hQ
  refine ⟨?_, hw, law.hasDerivAt_zero_of_isConstantCoefficient hW _ _, ?_⟩
  · simp [AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed, Function.update, Q, quadraticValue, hn]
  · simp [exprValue, Function.update, law.pow.pow_neg_one, hp]
    rw [← mul_assoc]
    congr 1
    simpa [affineValue, quadraticSlope] using ha.symm

/-- Use the quadratic leading term to read the proportionality factor. -/
theorem aligned_log_derivative (law : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" alignedAtMinusOne linearNumeratorBody
      (mul logWeight (v "I1")) [("I1", logarithmicDerivative)] := by
  refine log_derivative_reduction law (by decide) (by decide) fun env hc t => ?_
  simp [alignedAtMinusOne, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  have ha : env "b"*env "e" - 2*env "c"*env "d" = 0 := by linear_combination -hc.1
  have hz := mul_ne_zero (by norm_num : (2 : 𝕜) ≠ 0) hc.2.2
  refine ⟨hc.2.1, ?_, ?_⟩
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, hc.2.2]
  · simpa [exprValue, Function.update, div_eq_mul_inv] using aligned_numerator hc.2.2 ha t

/-- For a genuine line the proportionality factor is the constant numerator divided by the slope. -/
theorem affine_log_derivative (law : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" affineAtMinusOne linearNumeratorBody
      (mul affineWeight (v "I1")) [("I1", logarithmicDerivative)] := by
  refine log_derivative_reduction law (by decide) (by decide) fun env hc t => ?_
  simp [affineAtMinusOne, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  refine ⟨hc.2.2.1, ?_, ?_⟩
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, hc.2.2.2]
  · simp [affineValue, quadraticSlope, exprValue, Function.update, hc.1, hc.2.1, mul_assoc, hc.2.2.2]

/-- At nonresonant order the shifted-power primitive also works at zero linear coefficient. -/
theorem aligned_shifted_primitive (law : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" alignedAtShiftableOrder linearNumeratorBody shiftedPrimitive := by
  intro env hc t ht
  have hc := law.allConditionsHold_of_conditions hc
  simp [alignedAtShiftableOrder, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  have ha : env "b"*env "e" - 2*env "c"*env "d" = 0 := by linear_combination -hc.1
  have hc₂ : (2 : 𝕜)*env "c" ≠ 0 := mul_ne_zero (by norm_num) hc.2.2
  let Q := quadraticValue (env "a") (env "b") (env "c")
  let k := env "e" / (2*env "c")
  let J := env "p" + 1
  have hdom u (h : DefinedWithPowers I P (Function.update env "x" u) linearNumeratorBody) :
      P.powDefined (Q u) (env "p") := by
    have h := (law.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simpa [Q, quadraticValue, exprValue, Function.update] using h.2.2.2
  refine ⟨ht.mono (fun u hu => ?_), ?_⟩
  · have hd := law.pow.defined_add_one (hdom u hu)
    apply (law.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [TermIsDefined, exprValue, Expr.closed, Function.update, Q, quadraticValue, hc.2.1, hc.2.2, hd]
  · have dQ : HasDerivAt Q (quadraticSlope (env "b") (env "c") t) t := hasDerivAt_trinomial _ _ _ _
    have hd := (law.pow.hasDerivAt_comp (f := Q) (law.pow.defined_add_one (hdom t ht.self_of_nhds)) dQ).const_mul (k * J⁻¹)
    simp_rw [(law.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    have hRate := aligned_numerator hc.2.2 ha t
    convert hd using 1
    · funext u
      simp [exprValue, Function.update, Q, quadraticValue, k, J, div_eq_mul_inv]
    · change exprValue I P (Function.update env "x" t) linearNumeratorBody = _
      simp [exprValue, Function.update, J]
      rw [show env "d" + env "e" * t = _ from hRate]
      dsimp [k, J, Q]
      field_simp [hc.2.1, hc.2.2]

end OSR.Toolkit.AlignedQuadraticNumerator
