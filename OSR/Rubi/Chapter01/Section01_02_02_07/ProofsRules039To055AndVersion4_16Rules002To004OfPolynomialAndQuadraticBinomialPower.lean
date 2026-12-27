module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules029To055AndUnreleasedRules041To042AndVersion4_16Rules002To004
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule039PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule040PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule043PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule043PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule043PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule043PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule043PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule043PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule043PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule043PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule044PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule044PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule044PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule044PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule044PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule044PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule044PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule044PolynomialTimesXPowerTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule050PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule051PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule054PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule054PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_07Rule054PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule054PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule054PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule054PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.heads rubi01_02_02_07Rule054PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule054PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule055PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule055PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads rubi01_02_02_07Rule055PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule055PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_02_02_07Rule055PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule055PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads rubi01_02_02_07Rule055PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule055PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.conditions rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.body rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.result rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, ⟨k1, hi1⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k1 H13 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H13
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H13))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13))⟩, ⟨⟨H10, H11⟩, hp1.1⟩, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13))
  have hx2 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hs1 := L.root_sq _ hr1
  generalize P.pow (f * x) m = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X3 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X4 at *
  generalize I.ext.fn "Px" [x] = X5 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X3 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.conditions rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.body rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.result rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨-, ⟨k1, hi1⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k1 H12 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H12
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H12))⟩, ⟨⟨H9, H10⟩, hp1.1⟩, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H12))
  have hx2 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hs1 := L.root_sq _ hr1
  generalize P.pow (f * x) m = X1 at *
  generalize (d + e * x ^ 2) ^ k2 = X2 at *
  generalize I.root (a + c * x ^ 4) 2 = X3 at *
  generalize (a + c * x ^ 4) ^ k1 = X4 at *
  generalize I.ext.fn "Px" [x] = X5 at *
  obtain rfl : a = -(c * x ^ 4) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X3 ^ 2) + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨-, ⟨k1, hi1⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨H8, hp1.1⟩, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hx2 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize (d + e * x ^ 2) ^ k2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize I.ext.fn "Px" [x] = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, ⟨k1, hi1⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k1 H9 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H9
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))⟩, ⟨H7, hp1.1⟩, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize (d + e * x ^ 2) ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize I.ext.fn "Px" [x] = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, hq1, ⟨k1, rfl⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hn2 : b * e - c * d + c * e * x ^ 2 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x ^ 2 + c * x ^ 4 = (b * e - c * d + c * e
        * x ^ 2) * ((d + e * x ^ 2) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜)) (r := (d + e * x ^ 2) ^ k1 * (b * e - c * d + c * e * x ^ 2) ^ k1
      * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (b * e - c
          * d + c * e * x ^ 2) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul e, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x ^ 2) ^ k1 = (d + e * x ^ 2) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x ^ 2) (e := (k1 : 𝕜) + q) (r := P.pow (d + e * x ^ 2) q
      * (d + e * x ^ 2) ^ k1) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ^ 2 ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ^ 2 = ((b * e - c * d + c * e
        * x ^ 2)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H3)
  have hp3 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹
      * x ^ 2) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x ^ 2) ^ k1
      * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ^ 2 = (b * e - c * d + c * e
          * x ^ 2) * e ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H9, hp2.1⟩, ⟨H2, H3⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_07Version4_16Rule003PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.body rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.result rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn2 : -d + e * x ^ 2 ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 4 = (-d + e * x ^ 2) * (c * (d + e
        * x ^ 2) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 4) (e := (k1 : 𝕜)) (r := c ^ k1
      * (-d + e * x ^ 2) ^ k1 * (d + e * x ^ 2) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 4 = c * (-d + e * x ^ 2) * (d + e * x ^ 2)
          * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x ^ 2) ^ k1 = (d + e * x ^ 2) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x ^ 2) (e := (k1 : 𝕜) + q) (r := P.pow (d + e * x ^ 2) q
      * (d + e * x ^ 2) ^ k1) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ^ 2 ≠ 0 := by
    rw [show -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ^ 2 = (c * (-d + e
        * x ^ 2)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H5) (hn2)) (pow_ne_zero _ H2)
  have hp3 := L.pow_eq_of_zpow_eq (v := -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹
      * x ^ 2) (e := (k1 : 𝕜)) (r := c ^ k1 * (-d + e * x ^ 2) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ^ 2 = c * (-d + e * x ^ 2)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H7, hp2.1⟩, ⟨H1, H2⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads], fun E _ => rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads], fun E _ => rubi01_02_02_07Version4_16Rule004PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, h4⟩, h5⟩ := hF
  have r := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.X, fun v => ⟨trivial, by simp⟩⟩ ⟨1, one_ne_zero⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  refine ⟨⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, h4⟩, h5⟩, ?_⟩
  linear_combination P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p * r.2

theorem rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_02_02_07Version4_16Rule002PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
