module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules115To116
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: partial fractions over a squared quadratic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionAnyCoefficients with
  id := "integration.rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:105"
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.int 0)] }

theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.conditions rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.body rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.result rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions, rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨H3, Hr⟩, hx2⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ Hr]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hx2) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨H6, H7⟩, ⟨H3, Hr⟩, hn3⟩, ⟨H6, H7⟩, ⟨H3,
      Hr⟩, hn5⟩, ⟨⟨⟨H3, Hr⟩, hn6⟩, ⟨H3,
      Hr⟩, hn6⟩, ?_⟩
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_real : rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.HoldsForAllExponents .real := rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_off_all_cuts : rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.HoldsOffAllCuts .complex := rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionAnyCoefficients with
  id := "integration.rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:106"
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.int 0)] }

theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.conditions rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.body rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.result rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions, rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨H3, Hr⟩, hx2⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ Hr]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hx2) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, H8⟩, ⟨H3, Hr⟩, hn3⟩, ⟨⟨H6, H7⟩, H8⟩, ⟨H3,
      Hr⟩, hn5⟩, ⟨⟨⟨H3, Hr⟩, hn6⟩, ⟨H3,
      Hr⟩, hn6⟩, ?_⟩
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_real : rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.HoldsForAllExponents .real := rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_off_all_cuts : rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions.HoldsOffAllCuts .complex := rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
