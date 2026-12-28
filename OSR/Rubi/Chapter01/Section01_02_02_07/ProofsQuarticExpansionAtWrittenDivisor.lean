module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRule011
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Quartic partial fractions at the written divisor

The linear combination uses the actual printed scalar denominator
`2*a*e - d*(b+s)`, with `s = sqrt(b²-4*a*c)`, rather than the resultants
that select the rule. In particular `s = 0` is allowed when that scalar is
nonzero. The two varying factors already occur in the original denominator:
its nonzero product implies that both `d+e*x²` and the square root of the
source quartic are nonzero. The rule does not factor that varying radical.
The stationary discriminant radical instead uses its principal value in
the complex chart, including when its radicand is negative.
Thus no separate square-root sign test on the coefficient discriminant
is needed there.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the printed scalar divisor and its stationary root are required. -/
def rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor : CalculusRule := { rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients with
  id := "integration.rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:29"
  conditions := [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.int 0)] }

noncomputable def rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.heads : List HeadSemantics := []

private def discriminant : Expr := .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))

private def chart := rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.withRootAsParameter discriminant "Q"

theorem rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.conditions rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.body rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.result rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor, rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨-, -, hn6⟩ := hc
  have Hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  obtain ⟨H10, H11⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H11 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H10, hn1⟩, Hr, H10, H11⟩, ⟨⟨Hr,
      Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  generalize eD1 : 2 * a * e + -1 * d * (b + X2) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.heads rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.heads],
    fun E _ => rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

private theorem chart_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" chart.conditions chart.body chart.result chart.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp (config := {decide := true}) [chart, discriminant, CalculusRule.withRootAsParameter, CalculusRule.mapExpressions, Condition.replaceConstant, Expr.replaceConstant, List.map_cons, List.map_nil, rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor, rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c, env "Q" = Q at *
  obtain ⟨-, -, hn6⟩ := hc
  obtain ⟨H10, hn7, hn1⟩ := hF
  refine ⟨⟨⟨H10, hn1⟩, H10, hn7, hn1⟩, hn6, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize eD1 : 2 * a * e + -(d * (b + Q)) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.heads rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter discriminant "Q" (by decide) ?_ ?_
  · intro E env hc
    simp [discriminant, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, evalWithPowers]
  · exact ⟨by simp [rubi01_02_02_07Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.heads, AllHeadsHaveMeaning], fun E _ =>
      chart_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
