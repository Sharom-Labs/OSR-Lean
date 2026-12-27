module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.x rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.conditions rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.body rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.result
      rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.integrals rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution
    (.var rfl) (by decide)))) (.var rfl) (by decide)) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .of_linear_substitution
    (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedWithPowers]) (by
    simp [evalWithPowers, show rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.var rfl) (by decide))

theorem rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution .real :=
  rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.x rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.conditions rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.body rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.result
      rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.integrals rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution
    (.var rfl) (by decide)))) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp
    [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.var rfl) (by
    decide))

theorem rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution .real :=
  rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨H9, ⟨H9, H11⟩, H12⟩, rfl⟩

theorem rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.conditions rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.body rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.result rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, rfl⟩

theorem rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_real : rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  exact ⟨⟨⟨H9, H10⟩, ⟨H9, H12⟩, H13⟩, rfl⟩

theorem rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule044TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule044TwoBinomialPowersRewriting.body rubi01_02_03_03Rule044TwoBinomialPowersRewriting.result rubi01_02_03_03Rule044TwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule044TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨⟨H8, H9⟩, H10, H11⟩, rfl⟩

theorem rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule044TwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule044TwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "b" = b,
      env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n * (k1 : 𝕜)) (r := P.pow x (-1 * n) ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H12 ⊢
  have hn1 : P.pow x (-1 * n)
      * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x (-1 * n)) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n)
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d + e * P.pow x (-1 * n) = (P.pow x (-1 * n) * e + d) by ring, ])
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H8)
  have hn2 : e + d * (P.pow x (-1 * n))⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x (-1 * n))⁻¹ = ((P.pow x (-1 * n) * e + d)) / (P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x (-1 * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1
      * n) * e + d) ^ k1 * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) * e + d) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp3.1, hp1.1, hp5.1⟩, ⟨hp1.1, hp2.1⟩, H12⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  generalize P.pow x (-1 * n) = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X1 ^ 2)⁻¹) p = X3 at *
  generalize (X1 * e + d) ^ k1 = X4 at *
  field_simp

theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule048TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule048TwoBinomialPowersRewriting.body rubi01_02_03_03Rule048TwoBinomialPowersRewriting.result rubi01_02_03_03Rule048TwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule048TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := -2 * mn) (r := (P.pow x mn ^ 2)⁻¹) (-2) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := mn * (k1 : 𝕜)) (r := P.pow x mn ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * mn) (r := (P.pow x mn)⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H11 ⊢
  have hn1 : P.pow x mn * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x mn) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d + e * P.pow x mn = (P.pow x mn * e + d) by ring, ])
  have hx1 : P.pow x mn ≠ 0 := (L.pow_ne H8)
  have hn2 : e + d * (P.pow x mn)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x mn)⁻¹ = ((P.pow x mn
        * e + d)) / (P.pow x mn) by (generalize P.pow x mn = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz1 : P.pow x mn ^ (-k1) = (P.pow x mn ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x mn)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1 * (P.pow x mn ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x mn)⁻¹ = (P.pow x mn * e + d)
          * P.pow x mn ^ (-1 : ℤ) by (generalize P.pow x mn = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x mn), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp5.1⟩, hp1.1, H11⟩, ?_⟩
  have hx2 : P.pow x mn ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  generalize P.pow x mn = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize P.pow (a + c * (X1 ^ 2)⁻¹) p = X3 at *
  generalize (X1 * e + d) ^ k1 = X4 at *
  field_simp

theorem rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule048TwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule048TwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewriting_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_03_03Rule042TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule042TwoBinomialPowersRewriting.body rubi01_02_03_03Rule042TwoBinomialPowersRewriting.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_03_03Rule042TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H3 (by linear_combination -h)
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y n := hN.mono fun y hy => by
    obtain ⟨⟨H, _⟩, _, _⟩ := hy
    exact H
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (d) (b := -e) hn1 H4 hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule042TwoBinomialPowersRewriting.conditions (undefinedAtZerosOf rubi01_02_03_03Rule042TwoBinomialPowersRewriting.body rubi01_02_03_03Rule042TwoBinomialPowersRewriting.excluded) rubi01_02_03_03Rule042TwoBinomialPowersRewriting.result rubi01_02_03_03Rule042TwoBinomialPowersRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_03_03Rule042TwoBinomialPowersRewriting.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_03_03Rule042TwoBinomialPowersRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, _, Hx⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H10 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hn3 : -(P.pow x n * e) + d ≠ 0 := fun h => Hx (by linear_combination h)
  have hn4 : d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 = (-(P.pow x n * e) + d) * (P.pow x n
        * e + d) by ring]
    exact mul_ne_zero (hn3) (hn1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n * (d ^ 2 + -1
      * e ^ 2 * P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n * (d ^ 2 + -1
        * e ^ 2 * P.pow x n ^ 2)⁻¹ = (1) / ((P.pow x n
        * e + d)) by (rw [one_div]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 = D at *; field_simp; linear_combination eD)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hp3 := L.pow_eq_of_zpow_eq (v := d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n
      * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k1) (-k1) (hn2)
      (by push_cast; ring) (by
      rw [show d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n * (d ^ 2 + -1
          * e ^ 2 * P.pow x n ^ 2)⁻¹ = (P.pow x n
          * e + d) ^ (-1 : ℤ) by (rw [zpow_neg_one]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 = D at *; field_simp; linear_combination eD), ← zpow_mul (P.pow x n * e + d), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨⟨hp1.1, hn4⟩, H7, hp1.1, hn4⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads rubi01_02_03_03Rule042TwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads], fun E _ => ⟨rubi01_02_03_03Rule042TwoBinomialPowersRewriting_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads rubi01_02_03_03Rule042TwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads], fun E _ => ⟨rubi01_02_03_03Rule042TwoBinomialPowersRewriting_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

end

end OSR.Rubi
