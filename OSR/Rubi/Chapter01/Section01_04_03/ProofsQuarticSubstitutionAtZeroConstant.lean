module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRule010
import OSR.Toolkit.MonomialHeadWitness
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # The written quartic substitution at zero constant coefficient -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed selectors permit two pure quadratic polynomials in `x²`. -/
def rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted : CalculusRule :=
  { rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution with
    id := "integration.rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted"
    legacyId := none
    conditions := rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.conditions.dropLast }

def rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.heads : List HeadSemantics := rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads

private def quarticSample {K : Type} [Zero K] [One K] (s : String) : K := if s = "B" then 1 else 0

private theorem polynomialOfFunction_square_square {K : Type} [Field K] [Infinite K] :
    Heads.polynomialOfFunction (fun v : K => (v ^ 2) ^ 2) = Polynomial.X ^ 4 := by
  simpa only [show (4 : ℕ) = 2 * 2 by decide, pow_mul] using (polynomialOfFunction_monomial (K := K) 4)

private theorem isPolynomialFunction_square_square {K : Type} [Field K] :
    Heads.IsPolynomialFunction (⟨fun v : K => (v ^ 2) ^ 2, fun _ => True⟩ : PartialFunction K) := by
  simpa only [show (4 : ℕ) = 2 * 2 by decide, pow_mul] using (isPolynomialFunction_monomial (K := K) 4)

/-- At `u(t)=v(t)=t²`, `A=0`, `B=1`, the written residual has a zero denominator. -/
theorem rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.heads .real := by
  intro h
  let r := rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted
  have ha : (monomialHeads (K := ℝ) 2).Admits HeadSemantics.real rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.heads := by
    simp [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.heads, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads, monomialHeads, HeadInterpretation.ofList, lookupMeaning,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.isPolynomialMeaning, Heads.polynomialCoefficientMeaning, Heads.polynomialDegreeMeaning]
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl quarticSample (1 : ℝ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) ?_ (h.2 _ ha)
  · intro i hi
    simp only [r, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution, List.dropLast_cons_cons, List.dropLast_singleton,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      monomial_heads [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two, quarticSample, polynomialOfFunction_square_square, isPolynomialFunction_square_square, show Heads.natValue? (4 : ℝ) = some 4 from by simpa using (natValue_natCast (K := ℝ) 4), pow_mul]
  · filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw
    have hs : √((w ^ 2) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (sq_pos_of_ne_zero (pow_ne_zero 2 hw))).ne'
    monomial_heads [r, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, FieldInterpretation.real,
      PowerExtension.realWithHeads, Real.rpow_two, quarticSample, hw, hs]
    exact sq_nonneg _
  · monomial_heads [r, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, FieldInterpretation.real,
      PowerExtension.realWithHeads, Real.rpow_two, quarticSample, polynomialOfFunction_square_square, isPolynomialFunction_square_square]

/-- At `u(t)=v(t)=t²`, `A=0`, `B=1`, the written residual has a zero denominator. -/
theorem rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.heads .complex := by
  intro h
  let r := rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted
  have ha : (monomialHeads (K := ℂ) 2).Admits HeadSemantics.complex rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.heads := by
    simp [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted.heads, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads, monomialHeads, HeadInterpretation.ofList, lookupMeaning,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.isPolynomialMeaning, Heads.polynomialCoefficientMeaning, Heads.polynomialDegreeMeaning]
  have hr := (h.2 _ ha).2.2
  change r.HoldsOnDomain _ _ _ _ r.body at hr
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl quarticSample (1 : ℂ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) ?_ hr
  · intro i hi
    simp only [r, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution, List.dropLast_cons_cons, List.dropLast_singleton,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      monomial_heads [ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, FieldInterpretation.complex, PowerExtension.complexWithHeads, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, Complex.cpow_ofNat, quarticSample, polynomialOfFunction_square_square, isPolynomialFunction_square_square, show Heads.natValue? (4 : ℂ) = some 4 from by simpa using (natValue_natCast (K := ℂ) 4), pow_mul]
  · have hc : ContinuousAt (fun w : ℂ => (w ^ 2) ^ 2) 1 := by fun_prop
    have hrad : ∀ᶠ w : ℂ in 𝓝 1, (w ^ 2) ^ 2 ∈ Complex.slitPlane :=
      hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num), hrad] with w hw hs
    have htwo : ∃ k : ℤ, (2 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨2, by norm_num⟩
    have hfour : ∃ k : ℤ, (4 : ℂ) = ↑k ∧ (k < 0 → w ≠ 0) := ⟨4, by norm_num⟩
    monomial_heads [r, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Complex.cpow_ofNat, ComplexFunctions.sqrt,
      quarticSample, hw, hs, htwo, hfour]
  · monomial_heads [r, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitutionAsPrinted, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution, HasValueOffCuts, ArgumentsHaveValuesOffCuts, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Complex.cpow_ofNat, quarticSample, polynomialOfFunction_square_square, isPolynomialFunction_square_square]

end OSR.Rubi
