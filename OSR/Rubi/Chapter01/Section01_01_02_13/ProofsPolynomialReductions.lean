module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_13.StatedRules001To006
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantRemainder
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialConstantTerm
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.2.13: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.conditions rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.body rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.result rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.integrals := by
  refine L.reduction_holds_remainder_add_const_mul (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨s1, h1⟩ := hc
  obtain ⟨⟨⟨hf0, H1⟩, H2⟩, V1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (0) (1)
      (g := ⟨fun v => v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨1, one_ne_zero⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  refine ⟨r, fun x hF => ?_⟩
  obtain ⟨⟨⟨hf0, H1⟩, H2⟩, V1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have p1 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, L.pow.pow_two, p1, p2, H1, H2, H1v, H2v, H1n, H2n, V1, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (c + d * x) n = X0 at *
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize q x = Q at *
  generalize eT0 : c + d * x = Y0 at *
  generalize eT1 : a + b * x ^ 2 = Y1 at *
  field_simp

theorem rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads]) _ rfl)⟩

theorem rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion.heads]) _ rfl)⟩

theorem rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.conditions rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.body rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.result rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4⟩ := hc
  obtain ⟨⟨H1, hf0⟩, ⟨⟨R1, R2⟩, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : c + d * x ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1a
  have R2n : a + b * x ^ 2 ≠ 0 := by
    rw [← L.root_sq _ R2]
    exact pow_ne_zero 2 V1b
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := 0) (0) (Nat.cast_zero.symm)
  dsimp only [Heads.polynomialCoefficient] at hK
  have p1 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * ((e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  simp only [hdf, hK, L.pow.pow_two, p1, p2, p3, H1, H1v, H1n, V1a, V1b, R1, R2, R1n, R2n, H1r, H1l, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (e * x) m = X0 at *
  generalize eD0 : m + 1 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (c + d * x) 2 = W0 at *
  generalize T0e : c + d * x = T0 at *
  subst S0
  obtain rfl : c = W0 ^ 2 - (d*x) := by linear_combination T0e
  generalize eA0 : W0 ^ 2 - (d*x) = A0 at *
  have S1 := L.root_sq _ R2
  generalize I.root (a + b * x ^ 2) 2 = W1 at *
  generalize T1e : a + b * x ^ 2 = T1 at *
  subst S1
  obtain rfl : a = W1 ^ 2 - (b*x^2) := by linear_combination T1e
  generalize eA1 : W1 ^ 2 - (b*x^2) = A1 at *
  field_simp
  subst eA0 eA1 eD0
  ring

theorem rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.conditions rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.body rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.result rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.integrals := by
  refine L.reduction_holds_remainder_add_const_mul (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨s1, h1⟩ := hc
  obtain ⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (c) (d)
      (g := ⟨fun v => c + d * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  refine ⟨r, fun x hF => ?_⟩
  obtain ⟨⟨⟨hf0, H1⟩, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have p1 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * ((e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * ((c + d * x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d * x)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, L.pow.pow_two, p1, p2, p3, p4, p5, H1, H2, H3, H1v, H2v, H3v, H1n, H2n, H3n, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (e * x) m = X0 at *
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize q x = Q at *
  generalize eT0 : c + d * x = Y0 at *
  generalize eT1 : a + b * x ^ 2 = Y1 at *
  field_simp

theorem rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)⟩

end OSR.Rubi
