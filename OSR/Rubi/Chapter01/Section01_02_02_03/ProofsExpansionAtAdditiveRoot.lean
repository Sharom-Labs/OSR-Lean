module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Quartic expansion with a purely additive constant root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private abbrev additiveRadicand : Expr := .app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")

/-- The value of the additive radical may be zero; only the written `c` divisor must be nonzero. -/
def rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot : CalculusRule := { rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion with
  id := "integration.rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:79"
  conditions := [.defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)), .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.heads : List HeadSemantics := []

private theorem additive_expansion_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.conditions rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.body rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.result rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hn3 : c ≠ 0 := H2
  refine ⟨⟨⟨H3, H4⟩, H1, H3, H4⟩, ⟨⟨⟨H1, hn3⟩, hn3⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (-1 * a * c) 2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot_holds_real : rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.heads .real :=
  ⟨by simp [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.heads, AllHeadsHaveMeaning], fun E _ => additive_expansion_holds (InterpretationLaws.realWithHeads E)⟩

private def additiveChart : CalculusRule := rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.withRootAsParameter additiveRadicand "S"

private theorem additive_chart_holds (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" additiveChart.conditions additiveChart.body additiveChart.result additiveChart.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (config := {decide := true}) only [additiveChart, additiveRadicand, CalculusRule.withRootAsParameter,
    CalculusRule.mapExpressions, Condition.replaceConstant, Expr.replaceConstant, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion,
    List.map_cons, List.map_nil, ite_true, ite_false] at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true] at ⊢
  read_rule at hc hF ⊢
  obtain ⟨_, hc⟩ := hc
  obtain ⟨hq, hq0⟩ := hF
  refine ⟨⟨⟨hq, hq0⟩, hq, hq0⟩, ⟨hc, hc⟩, ?_⟩
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" + env "c" * x ^ 4) 2 = Q at *
  field_simp
  ring

theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot_holds_complex : rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter additiveRadicand "S" (by decide) ?_
    ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.heads], fun E _ => additive_chart_holds E⟩
  intro E env hc
  simp [additiveRadicand, HasValueOffCuts, Expr.closed]

/-- The additive radical vanishes in the cross-check, but both literal residuals have values. -/
example :
    let env : String → ℝ := fun s => if s = "a" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.body ∧ AllIntegrandsDefined .real .real env rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.integrals := by
  norm_num [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined,
    TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, Expr.closed, FieldInterpretation.real,
    PowerExtension.real, Real.sqrt_zero, Real.sqrt_one, intValue?_eq_some_iff]


/-- The negative constant radicand also has a value on the principal complex chart,
    while the variable source radicand is strictly off the cut at the sample point. -/
example :
    let env : String → ℂ := fun _ => 1
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    (∀ c ∈ rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      HasValueOffCuts I P .complex rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.varyingVariables env rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot.body := by
  have hp : (2 : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (by norm_num)
  have hs : ComplexFunctions.sqrt 2 ≠ 0 := by
    intro hz
    have h := InterpretationLaws.complex.root_sq 2 (by simp [FieldInterpretation.complex, intValue?_eq_some_iff])
    change ComplexFunctions.sqrt 2 ^ 2 = (2 : ℂ) at h
    simp [hz] at h
  norm_num [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    FieldInterpretation.complex, PowerExtension.complex, Expr.closed, evalWithPowers,
    DefinedWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex, intValue?_eq_some_iff, hp, hs, InterpretationLaws.complex.pow.pow_neg_one]

end OSR.Rubi
