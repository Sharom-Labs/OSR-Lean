module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03Version4_16.StatedVersion4_16Rule046
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.conditions rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.body rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero]
    at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "nn" = nn, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, -, -, -, H5, H6, H7, H8, H9, H10⟩ := hc
  have hn1 : -d ≠ 0 := fun h => H6 (by linear_combination -h)
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y n := hN.mono fun y hy => by
    obtain ⟨⟨H, _⟩, _⟩ := hy
    exact H
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (c) (b := -d) hn1 H7 hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.conditions (undefinedAtZerosOf rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.body rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.excluded) rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.result rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "nn" = nn, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, -, -, -, H5, H6, H7, H8, H9, H10⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H11, H12⟩, H13, H16⟩, _, Hx⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2]
  have hn1 : P.pow x n * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hn3 : -(P.pow x n * d) + c ≠ 0 := fun h => Hx (by linear_combination h)
  have hn4 : c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2 = (-(P.pow x n * d) + c) * (P.pow x n
        * d + c) by ring]
    exact mul_ne_zero (hn3) (hn1)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show c + d * P.pow x n = (P.pow x n * d + c) by ring, ])
  have hn2 : c * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * d * P.pow x n * (c ^ 2 + -1
      * d ^ 2 * P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * d * P.pow x n * (c ^ 2 + -1
        * d ^ 2 * P.pow x n ^ 2)⁻¹ = (1) / ((P.pow x n
        * d + c)) by (rw [one_div]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2 = D at *; field_simp; linear_combination eD)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hp3 := L.pow_eq_of_zpow_eq (v := c * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * d * P.pow x n
      * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k1) (-k1) (hn2)
      (by push_cast; ring) (by
      rw [show c * (c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * d * P.pow x n * (c ^ 2 + -1
          * d ^ 2 * P.pow x n ^ 2)⁻¹ = (P.pow x n
          * d + c) ^ (-1 : ℤ) by (rw [zpow_neg_one]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : c ^ 2 + -1 * d ^ 2 * P.pow x n ^ 2 = D at *; field_simp; linear_combination eD), ← zpow_mul (P.pow x n * d + c), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨H13, H16⟩, ⟨⟨hp1.1, hn4⟩, H11, hp1.1, hn4⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.heads rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.heads], fun E _ => ⟨rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.heads rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting.heads], fun E _ => ⟨rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_03_03Version4_16Rule046TwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

end

end OSR.Rubi
