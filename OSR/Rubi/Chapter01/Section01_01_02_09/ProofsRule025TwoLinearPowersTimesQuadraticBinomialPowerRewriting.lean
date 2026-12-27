module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRule025
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.conditions rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.body rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.result rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, Hr, -⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k3 : 𝕜)) (r := (f + g
      * x) ^ k3) k3 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H6)
      (by ring) (rfl)
  have hq_1 : I.root (-1 * a * c) 2 ^ 2 = -(a * c) := by
    rw [L.root_sq _ Hr]; ring
  have hn1 : c * (a + c * x ^ 2) ≠ 0 := by
    rw [show c * (a + c * x ^ 2) = c * (a + c * x ^ 2) by ring]
    exact mul_ne_zero (H6) ((L.pow.ne_zero _ _ H9))
  have hn2 : c * x - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x + I.root (-1 * a * c) 2) * h + 1 * hq_1)
  have hn3 : -1 * I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := -1 * I.root (-1 * a * c) 2 + c * x) (e := (k1 : 𝕜)) (r := (c
      * x - I.root (-1 * a * c) 2) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show -1 * I.root (-1 * a * c) 2 + c * x = (c * x - I.root (-1 * a * c) 2) by ring, ])
  have hn4 : c * x + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x - I.root (-1 * a * c) 2) * h + 1 * hq_1)
  have hn5 : I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := I.root (-1 * a * c) 2 + c * x) (e := (k1 : 𝕜)) (r := (c
      * x + I.root (-1 * a * c) 2) ^ k1) k1 (hn5)
      (by ring) (by
      rw [show I.root (-1 * a * c) 2 + c * x = (c * x + I.root (-1 * a * c) 2) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, Hr, hp5.1⟩, Hr, hp6.1⟩,
      ⟨hp4.1, (zpow_ne_zero k1 H6)⟩, ?_⟩
  have hq_2 : c * (a + c * x ^ 2) = 1 * ((c * x - I.root (-1 * a * c) 2) * (c * x + I.root (-1
      * a * c) 2)) := by
    linear_combination 1 * hq_1
  have hb1 : (c) ^ k1 = c ^ k1 := by
    rw [show c = c by ring, ]
  have hz1 : (a + c * x ^ 2) ^ k1 = (c * x - I.root (-1 * a * c) 2) ^ k1 * (c * x + I.root (-1
      * a * c) 2) ^ k1 * 1 * (c ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 H6, hb1, one_zpow]
  rw [hz1]
  ring

theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients.heads],
    fun E _ => rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
