module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-!
# Power recurrences at proportional affine factors

For `U = d + e x` and `V = f + g x` with `e V = g U`, the derivatives of
`-1/V` and `V^n` absorb the repeated affine pole. Integration by parts
leaves a residual with the quadratic power lowered by one. The source
expression and its power conventions are unchanged.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Integrate by parts when both affine factors have the same root. -/
def rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors : CalculusRule :=
  {rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion with
    id := rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion.id ++ "AtProportionalFactors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:155"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "p") (.pow (.var "e") (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (-1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f"))) (.int 0), .ne (.var "e") (.int 0)] }

private theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors.conditions rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors.body rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors.result rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors,
    rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansion, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨hp, huv⟩ := hF
  have hu : d + e * x ≠ 0 := fun h => huv (by rw [h, zero_mul])
  have ht : f + g * x ≠ 0 := fun h => huv (by rw [h, mul_zero])
  have hq := L.pow.ne_zero _ _ hp
  have hp' := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hp rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hprop : g * (d + e * x) - e * (f + g * x) = 0 := by linear_combination hc.1
  have he := hc.2
  refine ⟨⟨hp'.1, ht⟩, ⟨⟨he, hp, ht⟩, he⟩, ?_⟩
  rw [hp'.2]
  generalize P.pow (a + b * x + c * x ^ 2) p = Q at *
  generalize d + e * x = u, f + g * x = t, a + b * x + c * x ^ 2 = q at *
  field_simp
  linear_combination Q * q * hprop

theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors_holds_real :
    rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors_holds_complex :
    rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule093QuadraticPowerOverTwoLinearsExpansionAtProportionalFactors_holds_of_laws InterpretationLaws.complex

/-- Integrate by parts when both affine factors have the same root. -/
def rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors : CalculusRule :=
  {rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion with
    id := rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion.id ++ "AtProportionalFactors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:171"
    result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "n") (.var "e")) (.int (-1))) (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "n") (.var "e")) (.int (-1)))) (.var "p")) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (-1))))))]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f"))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "n") (.int 0)] }

private theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors.conditions rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors.body rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors.result rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors,
    rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansion, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨hn, hp⟩, hu⟩ := hF
  have ht := L.pow.ne_zero _ _ hn
  have hq := L.pow.ne_zero _ _ hp
  have hp' := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hp rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hprop : g * (d + e * x) - e * (f + g * x) = 0 := by linear_combination hc.1
  have he := hc.2.1
  have hn0 := hc.2.2
  have hd := mul_ne_zero hn0 he
  have hn' := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) hn rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  refine ⟨⟨hn, hp'.1⟩, ⟨⟨hd, hn, hp⟩, hd⟩, ?_⟩
  rw [hp'.2, hn'.2]
  generalize P.pow (a + b * x + c * x ^ 2) p = Q, P.pow (f + g * x) n = T at *
  generalize d + e * x = u, f + g * x = t, a + b * x + c * x ^ 2 = q at *
  field_simp
  linear_combination T * Q * n * q * hprop

theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors_holds_real :
    rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors_holds_complex :
    rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule110LinearPowerTimesQuadraticPowerOverLinearExpansionAtProportionalFactors_holds_of_laws InterpretationLaws.complex

/-- Lower the repeated affine pole without factoring either square root. -/
def rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors : CalculusRule :=
  {rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction with
    id := rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction.id ++ "AtProportionalFactors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:160"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))) (.var "e")) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))) (.var "e")) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))))]
    conditions := [.or (.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0))) (.ne (.var "c") (.int 0)),
      .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f"))) (.int 0), .ne (.var "e") (.int 0), .ne (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1))) (.int 0)] }

/-- No heads beyond the field operations and square roots. -/
def rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.heads : List HeadSemantics := []

private theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.body) rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.result rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors,
    rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "f" = f, env "g" = g at *
  obtain ⟨hq, ⟨⟨hm, hQ⟩, hV, htRoot⟩⟩ := hF
  have ht := L.ne_zero_of_root_ne_zero hV htRoot
  have hu := L.pow.ne_zero _ _ hm
  have hqRoot := L.root_ne_zero hQ hq
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 hm rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hd := mul_ne_zero hc.2.2.2 hc.2.2.1
  have hprop : g * (d + e * x) - e * (f + g * x) = 0 := by linear_combination hc.2.1
  refine ⟨⟨hp1.1, ⟨hV, hQ⟩, mul_ne_zero htRoot hqRoot⟩,
    ⟨⟨⟨hd, ⟨hp1.1, hQ⟩, hV, htRoot⟩, hd⟩, fun _ => hq, fun _ => ht⟩, ?_⟩
  rw [show m + 1 + (-1) = m by ring, hp1.2]
  simp only [zero_mul, zero_add]
  have hs := L.root_sq _ hQ
  generalize P.pow (d + e * x) m = M, I.root (f + g * x) 2 = V, I.root (a + b * x + c * x ^ 2) 2 = Q at *
  generalize d + e * x = u, f + g * x = t, a + b * x + c * x ^ 2 = q at *
  rw [← hs] at *
  have he := hc.2.2.1
  generalize hk : (2 * m + 1) * e = k at hd ⊢
  field_simp
  rw [← hk]
  linear_combination -M * Q ^ 2 * hprop

private theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.conditions rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.body rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_ofNat, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h0 := hc.1
  by_cases h2 : c = 0
  · by_cases h1 : b = 0
    · exact .of_forall fun y => by simp_all
    · exact (eventually_ne_zero_linear a h1 x).mono fun y h => by simpa [h2] using h
  · exact eventually_ne_zero_quadratic a b h2 x

theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.heads rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.heads], fun E _ => ⟨rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
    (rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.heads rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors.heads], fun E _ => ⟨rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
    (rubi01_02_01_03Rule098LinearPowerTimesSqrtQuadraticOverSqrtLinearReductionAtProportionalFactors_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

end OSR.Rubi
