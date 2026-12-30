module

public import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsForQuarticPolynomialWeightOrderRaising
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.ReductionGivenDerivative -- shake: keep (the proof re-elaborates its given-derivative recurrence)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.QuarticWeightOrderRaising

@[expose] public section

/-! # Read the same coefficient heads in the two order-raising charts -/

namespace OSR.Rubi.QuarticPolynomialWeightOrderRaising
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

/-- Even polynomial differentiation scales the same three coefficients
already read by the literal `Coeff` heads in both rules. -/
private theorem derivative_even_polynomial (a b c t : K) :
    HasDerivAt (fun x : K => a + b*x^2 + c*x^4) (2*b*t + 4*c*t^3) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  convert h.fun_add (((hasDerivAt_id' t).pow 4).const_mul c) using 1
  ring

private abbrev num (I : FieldInterpretation K) (t : K) := I.ext.fn "P4x" [t^2]
private abbrev innerPoly (I : FieldInterpretation K) : PartialFunction K :=
  ⟨fun t => I.ext.fn "P4x" [t], fun t => I.ext.fnDefined "P4x" [t]⟩
private abbrev evenPoly (I : FieldInterpretation K) : PartialFunction K :=
  ⟨num I, fun t => I.ext.fnDefined "P4x" [t^2]⟩

private abbrev DegreeBound (I : FieldInterpretation K) : Prop :=
  I.lt (I.ext.bind Heads.polynomialDegree.sym [(innerPoly I).val] []) 2 ∨
    2 = I.ext.bind Heads.polynomialDegree.sym [(innerPoly I).val] []

private theorem coefficients_from_tests (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hpoly : I.ext.pred Heads.isPolynomial.sym [innerPoly I] []) (hdegree : DegreeBound I) :
    ∃ k0 k2 k4 : K,
      (I.ext.bindDefined Heads.polynomialCoefficient.sym [evenPoly I] [0] ∧
        I.ext.bind Heads.polynomialCoefficient.sym [num I] [0] = k0) ∧
      (I.ext.bindDefined Heads.polynomialCoefficient.sym [evenPoly I] [2] ∧
        I.ext.bind Heads.polynomialCoefficient.sym [num I] [2] = k2) ∧
      (I.ext.bindDefined Heads.polynomialCoefficient.sym [evenPoly I] [4] ∧
        I.ext.bind Heads.polynomialCoefficient.sym [num I] [4] = k4) ∧
      ∀ t, num I t = k0 + k2*t^2 + k4*t^4 := by
  have hf := (hP _ _).1 hpoly
  exact exists_coefficients_of_comp_sq LP hC hX hf
    (fun t => ⟨(hf.choose_spec (t^2)).1, rfl⟩) hdegree

/-- All four combinations use the same product-rule certificate. -/
theorem chart_holds_of_laws (LP : PolynomialLawsNearPoint I P)
    (hroot : ∀ u, I.rootDefined u 2 → u ≠ 0 →
      HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (full homogeneous : Bool) :
    ReductionHoldsForAllExponents I P "x" (raiseWeight full homogeneous).conditions
      (parent full).body (raiseWeight full homogeneous).result (raiseWeight full homogeneous).integrals := by
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds_of_given_derivative (by cases full <;> cases homogeneous <;> decide)
    fun env hc t hF => ?_
  let b₀ := if full then env "b" else 0
  let V := fun u : K => env "d" + env "e"*u^2
  let W := fun u : K => env "a" + b₀*u^2 + env "c"*u^4
  let s := (if homogeneous then 2*env "e" else -2*env "d")*(env "q"+1)
  have hpoly : I.ext.pred Heads.isPolynomial.sym [innerPoly I] [] := by
    cases full <;> simpa [innerPoly, Heads.isPolynomial, evalBodiesAsFunctionsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers] using hc.1.2.2
  have hdegree : DegreeBound I := by
    cases full <;> simpa [DegreeBound, innerPoly, Heads.polynomialDegree, exprValue, evalWithPowers, evalBodies,
      evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalArgumentsWithPowers, eval, evalArguments] using hc.2.1.2.2
  have hden : s ≠ 0 := by
    cases full <;> cases homogeneous <;>
      simp only [s, raiseWeight, parent, rule3, rule4,
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, polynomialTests, writtenTests,
    primitive, den, residual, rootQuotient, rootQuotientDerivative, quarticDerivative, quarticBase, radical, polynomialWeight, polynomialWeightDerivative, coeff, shifted, weightBase, xSquare, xFourth,
    x, a, b, c, d, e, q, v, z, mul, add, sub, divE, powE,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    exprValue, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    conditionHoldsWithPowers_pred, Expr.args, Expr.closed, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
    String.reduceEq, ne_eq, not_false_eq_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Function.update_of_ne, Function.update_self,
    List.take_succ_cons, List.append_nil, List.take_zero, List.cons_append, List.nil_append,
    Bool.false_eq_true, ite_false, ite_true, and_true, true_and, false_and, false_or,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, Int.reduceLT,
    zpow_ofNat, zpow_neg_one, div_eq_mul_inv] at hc ⊢ <;> tauto
  have hz : homogeneous = true → env "d" = 0 := by
    intro hb
    subst homogeneous
    cases full <;> simp only [raiseWeight, parent, rule3, rule4,
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, polynomialTests, writtenTests,
    primitive, den, residual, rootQuotient, rootQuotientDerivative, quarticDerivative, quarticBase, radical, polynomialWeight, polynomialWeightDerivative, coeff, shifted, weightBase, xSquare, xFourth,
    x, a, b, c, d, e, q, v, z, mul, add, sub, divE, powE,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    exprValue, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    conditionHoldsWithPowers_pred, Expr.args, Expr.closed, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
    String.reduceEq, ne_eq, not_false_eq_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Function.update_of_ne, Function.update_self,
    List.take_succ_cons, List.append_nil, List.take_zero, List.cons_append, List.nil_append,
    Bool.false_eq_true, ite_false, ite_true, and_true, true_and, false_and, false_or,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, Int.reduceLT,
    zpow_ofNat, zpow_neg_one, div_eq_mul_inv] at hc <;> tauto
  have hp3 (u : K) : P.pow u 3 = u^3 := by simpa using L.pow.pow_int u 3
  have hp4 (u : K) : P.pow u 4 = u^4 := by simpa using L.pow.pow_int u 4
  have source : P.powDefined (V t) (env "q") ∧ I.rootDefined (W t) 2 ∧ I.root (W t) 2 ≠ 0 := by
    cases full <;> simp only [V, W, b₀, zero_mul, add_zero, L.pow.pow_two, L.pow.pow_neg_one, hp4, toInt_ofNat, toInt_neg_one, Option.some.injEq,
        exists_eq_left', Int.reduceLT, forall_const, raiseWeight, parent, rule3, rule4,
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, polynomialTests, writtenTests,
    primitive, den, residual, rootQuotient, rootQuotientDerivative, quarticDerivative, quarticBase, radical, polynomialWeight, polynomialWeightDerivative, coeff, shifted, weightBase, xSquare, xFourth,
    x, a, b, c, d, e, q, v, z, mul, add, sub, divE, powE,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    exprValue, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    conditionHoldsWithPowers_pred, Expr.args, Expr.closed, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
    String.reduceEq, ne_eq, not_false_eq_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Function.update_of_ne, Function.update_self,
    List.take_succ_cons, List.append_nil, List.take_zero, List.cons_append, List.nil_append,
    Bool.false_eq_true, ite_false, ite_true, and_true, true_and, false_and, false_or,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, Int.reduceLT,
    zpow_ofNat, zpow_neg_one, div_eq_mul_inv] at hF ⊢ <;> tauto
  obtain ⟨hV, hW, hS⟩ := source
  obtain ⟨k0, k2, k4, h0, h2, h4, hN⟩ := coefficients_from_tests LP hP hC hX hpoly hdegree
  let T := fun u : K => num I u / I.root (W u) 2
  let T' := ((2*k2*t + 4*k4*t^3) - num I t * ((2*b₀*t + 4*env "c"*t^3)/(2*W t))) / I.root (W t) 2
  have dN : HasDerivAt (num I) (2*k2*t + 4*k4*t^3) t :=
    (derivative_even_polynomial k0 k2 k4 t).congr_of_eventuallyEq (.of_forall hN)
  have dW := derivative_even_polynomial (env "a") b₀ (env "c") t
  have dT : HasDerivAt T T' t := deriv_polynomial_over_root L.root_sq hroot dN dW hW hS
  have hW0 := L.ne_zero_of_root_ne_zero hW hS
  have hV1 := L.pow.defined_add_one hV
  have ht : homogeneous = true → t ≠ 0 := by
    intro hb ht0
    exact L.pow.ne_zero _ _ hV (by simp [V, hz hb, ht0])
  let F := P.pow (V t) (env "q") * T t
  let R := P.pow (V t) (env "q"+1) * (if homogeneous then T'/t - T t/t^2
    else (2*env "q"+3)*T t+t*T')
  have dB : HasDerivAt (fun u : K => (if homogeneous then T u/u else u*T u)*P.pow (V u) (env "q"+1))
      (s*F+R) t := by
    cases homogeneous
    · simpa [s, F, R, V, neg_mul] using PowerDerivativeLaws.raise_quadratic_weight L.pow dT hV
    · have he : P.powDefined (env "e"*t^2) (env "q") := by simpa [V, hz rfl] using hV
      simpa [s, F, R, V, hz rfl] using PowerDerivativeLaws.raise_homogeneous_quadratic_weight L.pow dT he
  have hsum := recovered_from_raised_derivative hden (rfl : s*F+R = s*F+R)
  have hfn : ∀ u, I.ext.fnDefined "P4x" [u] := fun u => (((hP _ _).1 hpoly).choose_spec u).1
  simp only [Heads.polynomialCoefficient, num] at h2 h4
  refine ⟨(1/s)*(s*F+R), ?_, ?_, ?_, ?_⟩
  · have h := dB.const_mul (1/s)
    cases full <;> cases homogeneous <;>
      simpa [primitive, den, rootQuotient, quarticBase, radical, polynomialWeight, weightBase, shifted, xSquare, xFourth, mul, add, divE, powE, z, v, x, q, d, e, a, b, c,
        exprValue, evalWithPowers, evalArgumentsWithPowers, Expr.args, V, W, b₀, T, num, s, zpow_ofNat, div_eq_mul_inv, L.pow.pow_two, hp4]
        using h
  · exact L.hasDerivAt_zero_of_isConstantCoefficient (by cases homogeneous <;> decide) env t
  · have ht0 := ht
    have hnum : num I = (fun u => k0 + k2*u^2 + k4*u^4) := funext hN
    cases full <;> cases homogeneous <;>
      simp only [V, W, b₀, s, num, evenPoly, L.pow.pow_two, L.pow.pow_neg_one, hp4, toInt_ofNat, toInt_neg_one, Option.some.injEq,
        exists_eq_left', Int.reduceLT, forall_const, zero_mul, add_zero,
        hden, hfn, hV1, hW, hS, hW0, h2.1, h4.1, ht0, raiseWeight, parent, rule3, rule4,
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, polynomialTests, writtenTests,
    primitive, den, residual, rootQuotient, rootQuotientDerivative, quarticDerivative, quarticBase, radical, polynomialWeight, polynomialWeightDerivative, coeff, shifted, weightBase, xSquare, xFourth,
    x, a, b, c, d, e, q, v, z, mul, add, sub, divE, powE,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    exprValue, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    conditionHoldsWithPowers_pred, Expr.args, Expr.closed, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
    String.reduceEq, ne_eq, not_false_eq_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Function.update_of_ne, Function.update_self,
    List.take_succ_cons, List.append_nil, List.take_zero, List.cons_append, List.nil_append,
    Bool.false_eq_true, ite_false, ite_true, and_true, true_and, false_and, false_or,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, Int.reduceLT,
    zpow_ofNat, zpow_neg_one, div_eq_mul_inv] at hden hV1 hW hS hW0 h2 h4 ⊢ <;>
      simp_all only [evenPoly, num, two_ne_zero, mul_ne_zero, pow_ne_zero, true_and, and_true, not_false_eq_true,
        Bool.true_eq, false_implies, true_or, nonempty_prop, exists_const, OfNat.ofNat_ne_zero, ne_eq, mul_eq_zero, not_or] <;>
      rw [← hnum] <;> exact ⟨h2.1, h4.1⟩
  · cases full <;> cases homogeneous <;>
      simp only [V, W, b₀, T, T', num, s, F, R, h2.2, h4.2, hp3, L.pow.pow_two, L.pow.pow_neg_one, hp4, toInt_ofNat, toInt_neg_one, Option.some.injEq,
        exists_eq_left', Int.reduceLT, forall_const,
        zero_mul, add_zero, zpow_neg_one, raiseWeight, parent, rule3, rule4,
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, polynomialTests, writtenTests,
    primitive, den, residual, rootQuotient, rootQuotientDerivative, quarticDerivative, quarticBase, radical, polynomialWeight, polynomialWeightDerivative, coeff, shifted, weightBase, xSquare, xFourth,
    x, a, b, c, d, e, q, v, z, mul, add, sub, divE, powE,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    exprValue, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    conditionHoldsWithPowers_pred, Expr.args, Expr.closed, DefinedSomewhere, DefinedSomewhereWithPowers, Defined, DefinedArguments,
    String.reduceEq, ne_eq, not_false_eq_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Function.update_of_ne, Function.update_self,
    List.take_succ_cons, List.append_nil, List.take_zero, List.cons_append, List.nil_append,
    Bool.false_eq_true, ite_false, ite_true, and_true, true_and, false_and, false_or,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg, Int.reduceLT,
    zpow_ofNat, zpow_neg_one, div_eq_mul_inv] at hsum ⊢ <;>
      convert hsum using 1 <;> ring

noncomputable abbrev heads := [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

theorem chart_holds_real (full homogeneous : Bool) :
    (raiseWeight full homogeneous).HoldsForAllExponentsWithHeads heads .real := by
  refine ⟨by simp [heads, AllHeadsHaveMeaning, Heads.isPolynomial,
    Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE => ?_⟩
  have h := chart_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
    InverseFunctionDerivativeLaws.real.root
    (hE Heads.isPolynomial (by simp [heads]) _ rfl)
    (hE Heads.polynomialCoefficient (by simp [heads]) _ rfl)
    (hE Heads.polynomialDegree (by simp [heads]) _ rfl) full homogeneous
  cases full <;> cases homogeneous <;> exact h

theorem chart_holds_complex (full homogeneous : Bool) :
    (raiseWeight full homogeneous).HoldsForAllExponentsWithHeads heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts
    (by cases full <;> cases homogeneous <;> decide)
  refine ⟨by simp [heads, AllHeadsHaveMeaning, Heads.isPolynomial,
    Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE => ?_⟩
  have h := chart_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
    InverseFunctionDerivativeLaws.complex.root
    (hE Heads.isPolynomial (by simp [heads]) _ rfl)
    (hE Heads.polynomialCoefficient (by simp [heads]) _ rfl)
    (hE Heads.polynomialDegree (by simp [heads]) _ rfl) full homogeneous
  cases full <;> cases homogeneous <;> exact h

end OSR.Rubi.QuarticPolynomialWeightOrderRaising
