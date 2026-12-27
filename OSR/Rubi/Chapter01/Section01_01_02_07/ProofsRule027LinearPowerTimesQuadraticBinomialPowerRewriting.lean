module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule027
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.conditions rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.body rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.result rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, ⟨H6, Hr⟩, -⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H4)
      (by ring) (rfl)
  have hq_1 : a * I.root (-1 * b * a⁻¹) 2 ^ 2 = -b := by
    rw [L.root_sq _ Hr]; field_simp
  have hn1 : x * I.root (-1 * b * a⁻¹) 2 - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    linear_combination -(a * (x * I.root (-1 * b * a⁻¹) 2 + 1)) * h + x ^ 2 * hq_1)
  have hn2 : 1 + -1 * I.root (-1 * b * a⁻¹) 2 * x ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hp4 := L.pow_eq_of_zpow_eq (v := 1 + -1 * I.root (-1 * b * a⁻¹) 2
      * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (x * I.root (-1 * b * a⁻¹) 2 - 1) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show 1 + -1 * I.root (-1 * b * a⁻¹) 2 * x = (-1 : 𝕜) * (x * I.root (-1 * b
          * a⁻¹) 2 - 1) by ring, mul_zpow])
  have hn3 : x * I.root (-1 * b * a⁻¹) 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    linear_combination -(a * (x * I.root (-1 * b * a⁻¹) 2 - 1)) * h + x ^ 2 * hq_1)
  have hn4 : 1 + I.root (-1 * b * a⁻¹) 2 * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := 1 + I.root (-1 * b * a⁻¹) 2 * x) (e := (k1 : 𝕜)) (r := (x
      * I.root (-1 * b * a⁻¹) 2 + 1) ^ k1) k1 (hn4)
      (by ring) (by
      rw [show 1 + I.root (-1 * b * a⁻¹) 2 * x = (x * I.root (-1 * b * a⁻¹) 2 + 1) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨hp1.1, ⟨H4, Hr⟩, hp4.1⟩, ⟨H4, Hr⟩, hp5.1⟩,
      hp3.1, ?_⟩
  have hq_2 : -1 * (a + b * x ^ 2) = a * ((x * I.root (-1 * b * a⁻¹) 2 - 1) * (x * I.root (-1 * b
      * a⁻¹) 2 + 1)) := by
    linear_combination -x ^ 2 * hq_1
  have hb1 : (-1) ^ k1 = (-1 : 𝕜) ^ k1 := by
    rw [show -1 = (-1 : 𝕜) by ring, ]
  have hb2 : (a) ^ k1 = a ^ k1 := by
    rw [show a = a by ring, ]
  have hz1 : (a + b * x ^ 2) ^ k1 = (x * I.root (-1 * b * a⁻¹) 2 - 1) ^ k1 * (x * I.root (-1 * b
      * a⁻¹) 2 + 1) ^ k1 * a ^ k1 * ((-1 : 𝕜) ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 (by norm_num), hb1, hb2]
  rw [hz1]
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    generalize (c + d * x) ^ k2 = X1 at *
    generalize a ^ k1 = X2 at *
    generalize I.root (-1 * b * a⁻¹) 2 = X3 at *
    generalize (x * X3 - 1) ^ k1 = X5 at *
    generalize (x * X3 + 1) ^ k1 = X6 at *
    field_simp
  · rw [hsg]
    have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    generalize (c + d * x) ^ k2 = X1 at *
    generalize a ^ k1 = X2 at *
    generalize I.root (-1 * b * a⁻¹) 2 = X3 at *
    generalize (x * X3 - 1) ^ k1 = X5 at *
    generalize (x * X3 + 1) ^ k1 = X6 at *
    field_simp

theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_01_02_07Rule027LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
