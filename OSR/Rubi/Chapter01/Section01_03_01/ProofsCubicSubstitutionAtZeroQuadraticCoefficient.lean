module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules001To020
import OSR.Toolkit.MonomialHeadWitness
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed cubic selector allows zero quadratic coefficient. -/
def rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted : CalculusRule :=
  { rubi01_03_01Rule008PolynomialPowerSubstitution with
    id := "integration.rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted"
    legacyId := none
    conditions := rubi01_03_01Rule008PolynomialPowerSubstitution.conditions.dropLast }

def rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.heads : List HeadSemantics :=
  rubi01_03_01Rule008PolynomialPowerSubstitution.heads

/-- For `Px(x)=x³` the printed residual inverts the zero quadratic coefficient. -/
theorem rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.heads .real := by
  intro h
  let r := rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted
  have ha : (monomialHeads (K := ℝ) 3).Admits HeadSemantics.real rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.heads := by
    simp [rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.heads,
      rubi01_03_01Rule008PolynomialPowerSubstitution.heads, monomialHeads, HeadInterpretation.ofList, lookupMeaning,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.isPolynomialMeaning, Heads.polynomialCoefficientMeaning, Heads.polynomialDegreeMeaning]
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl (fun _ => 1) (1 : ℝ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) ?_ (h.2 _ ha)
  · intro i hi
    simp only [r, rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted, rubi01_03_01Rule008PolynomialPowerSubstitution,
      List.dropLast_cons_cons, List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      monomial_heads [rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted, rubi01_03_01Rule008PolynomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers,
        FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]
  · filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw
    have h1 : ∃ k : ℤ, (1 : ℝ) = ↑k := ⟨1, by norm_num⟩
    monomial_heads [rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted, rubi01_03_01Rule008PolynomialPowerSubstitution, r, DefinedWithPowers, DefinedArgumentsWithPowers, FieldInterpretation.real, PowerExtension.realWithHeads, hw, h1]
  · monomial_heads [rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted, rubi01_03_01Rule008PolynomialPowerSubstitution, r, DefinedWithPowers, DefinedArgumentsWithPowers, evalBodiesAsFunctionsWithPowers,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]

/-- For `Px(x)=x³` the printed residual inverts the zero quadratic coefficient. -/
theorem rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.heads .complex := by
  intro h
  let r := rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted
  have ha : (monomialHeads (K := ℂ) 3).Admits HeadSemantics.complex rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.heads := by
    simp [rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted.heads,
      rubi01_03_01Rule008PolynomialPowerSubstitution.heads, monomialHeads, HeadInterpretation.ofList, lookupMeaning,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.isPolynomialMeaning, Heads.polynomialCoefficientMeaning, Heads.polynomialDegreeMeaning]
  have hr := (h.2 _ ha).2.2
  change r.HoldsOnDomain _ _ _ _ r.body at hr
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl (fun _ => 1) (1 : ℂ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) ?_ hr
  · intro i hi
    simp only [r, rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted, rubi01_03_01Rule008PolynomialPowerSubstitution,
      List.dropLast_cons_cons, List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      monomial_heads [rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted, rubi01_03_01Rule008PolynomialPowerSubstitution, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, evalBodiesAsFunctionsWithPowers,
        FieldInterpretation.complex, PowerExtension.complexWithHeads, PrincipalDomain.complex,
        Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Complex.cpow_ofNat]
  · filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw
    have h1 : ∃ k : ℤ, (1 : ℂ) = ↑k := ⟨1, by norm_num⟩
    monomial_heads [rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted, rubi01_03_01Rule008PolynomialPowerSubstitution, r, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, FieldInterpretation.complex, PowerExtension.complexWithHeads, PrincipalDomain.complex,
        Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, hw, h1]
  · monomial_heads [rubi01_03_01Rule008PolynomialPowerSubstitutionAsPrinted, rubi01_03_01Rule008PolynomialPowerSubstitution, r, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, evalBodiesAsFunctionsWithPowers,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, PrincipalDomain.complex,
        Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Complex.cpow_ofNat]

end OSR.Rubi
