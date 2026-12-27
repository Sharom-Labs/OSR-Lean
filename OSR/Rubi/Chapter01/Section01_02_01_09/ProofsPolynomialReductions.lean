module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedRules001To020
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.1.9: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.conditions rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.body rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.result rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1) (r := P.pow (d + e * x + f * x ^ 2) q * ((d + e * x + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1) (r := P.pow (d + e * x + f * x ^ 2) q * (d + e * x + f * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x + f * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x + c * x ^ 2) p = X0 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X1 at *
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize eT1 : d + e * x + f * x ^ 2 = Y1 at *
  generalize eD0 : b ^ 2 + -1 * 4 * a * c = D0 at *
  generalize eD1 : (c * d + -1 * a * f) ^ 2 + -1 * (b * d + -1 * a * e) * (c * e + -1 * b * f) = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eT0 eT1 eD0 eD1 eD2
  ring

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.body rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.result rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1) (r := P.pow (d + e * x + f * x ^ 2) q * ((d + e * x + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1) (r := P.pow (d + e * x + f * x ^ 2) q * (d + e * x + f * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x + f * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + c * x ^ 2) p = X0 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X1 at *
  generalize eT0 : a + c * x ^ 2 = Y0 at *
  generalize eT1 : d + e * x + f * x ^ 2 = Y1 at *
  generalize eD0 : a * c * e ^ 2 + (c * d + -1 * a * f) ^ 2 = D0 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule011PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.result rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + f * x ^ 2) (e := q + -1) (r := P.pow (d + f * x ^ 2) q * ((d + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + f * x ^ 2) (e := q + 1) (r := P.pow (d + f * x ^ 2) q * (d + f * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + f * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x + c * x ^ 2) p = X0 at *
  generalize P.pow (d + f * x ^ 2) q = X1 at *
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize eT1 : d + f * x ^ 2 = Y1 at *
  generalize eD0 : b ^ 2 + -1 * 4 * a * c = D0 at *
  generalize eD1 : b ^ 2 * d * f + (c * d + -1 * a * f) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eT0 eT1 eD0 eD1 eD2
  ring

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.conditions rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.body rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.result rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1) (r := P.pow (d + e * x + f * x ^ 2) q * ((d + e * x + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1) (r := P.pow (d + e * x + f * x ^ 2) q * (d + e * x + f * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x + f * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (((a + b * x + c * x ^ 2)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x + c * x ^ 2) p = X0 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X1 at *
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize eT1 : d + e * x + f * x ^ 2 = Y1 at *
  generalize eD0 : p + q + 1 = D0 at *
  generalize eD1 : 2 * p + 2 * q + 3 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule013PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.body rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.result rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1) (r := P.pow (d + e * x + f * x ^ 2) q * ((d + e * x + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1) (r := P.pow (d + e * x + f * x ^ 2) q * (d + e * x + f * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x + f * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1 + -1) (r := P.pow (a + c * x ^ 2) p * (((a + c * x ^ 2)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + c * x ^ 2) p = X0 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X1 at *
  generalize eT0 : a + c * x ^ 2 = Y0 at *
  generalize eT1 : d + e * x + f * x ^ 2 = Y1 at *
  generalize eD0 : p + q + 1 = D0 at *
  generalize eD1 : 2 * p + 2 * q + 3 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule014PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.result rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + f * x ^ 2) (e := q + -1) (r := P.pow (d + f * x ^ 2) q * ((d + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + f * x ^ 2) (e := q + 1) (r := P.pow (d + f * x ^ 2) q * (d + f * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + f * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (((a + b * x + c * x ^ 2)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x + c * x ^ 2) p = X0 at *
  generalize P.pow (d + f * x ^ 2) q = X1 at *
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize eT1 : d + f * x ^ 2 = Y1 at *
  generalize eD0 : p + q + 1 = D0 at *
  generalize eD1 : 2 * p + 2 * q + 3 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule015PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.conditions rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.body rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.result rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2⟩ := hc
  obtain ⟨hf0, ⟨R1, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : d + e * x + f * x ^ 2 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, V1a, V1b, R1, R1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize I.root (d + e * x + f * x ^ 2) 2 = W0 at *
  field_simp
  subst eT0
  ring

theorem rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule018PolynomialOverProductOfQuadraticAndSqrtQuadraticExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.conditions rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.body rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.result rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2⟩ := hc
  obtain ⟨hf0, ⟨R1, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : d + e * x + f * x ^ 2 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, V1a, V1b, R1, R1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : a + c * x ^ 2 = Y0 at *
  generalize I.root (d + e * x + f * x ^ 2) 2 = W0 at *
  field_simp
  subst eT0
  ring

theorem rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule019PolynomialOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2⟩ := hc
  obtain ⟨hf0, ⟨R1, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : d + f * x ^ 2 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, V1a, V1b, R1, R1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize I.root (d + f * x ^ 2) 2 = W0 at *
  field_simp
  subst eT0
  ring

theorem rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule020PolynomialOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.conditions rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.body rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.result rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1) (r := P.pow (d + e * x + f * x ^ 2) q * ((d + e * x + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1 * 1) (r := P.pow (d + e * x + f * x ^ 2) q * ((d + e * x + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1 * 1 + -1) (r := P.pow (d + e * x + f * x ^ 2) q * (((d + e * x + f * x ^ 2)) ^ 2)⁻¹) (1) ((-2)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x + c * x ^ 2) p = X0 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X1 at *
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize eT1 : d + e * x + f * x ^ 2 = Y1 at *
  generalize eD0 : b ^ 2 + -1 * 4 * a * c = D0 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule007PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.body rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.result rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1) (r := P.pow (d + e * x + f * x ^ 2) q * ((d + e * x + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1 * 1) (r := P.pow (d + e * x + f * x ^ 2) q * ((d + e * x + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x + f * x ^ 2) (e := q + -1 * 1 + -1) (r := P.pow (d + e * x + f * x ^ 2) q * (((d + e * x + f * x ^ 2)) ^ 2)⁻¹) (1) ((-2)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + c * x ^ 2) p = X0 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X1 at *
  generalize eT0 : a + c * x ^ 2 = Y0 at *
  generalize eT1 : d + e * x + f * x ^ 2 = Y1 at *
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eT1 eD0
  ring

theorem rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule008PolynomialTimesQuadraticBinomialPowerTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.result rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "f" = f, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  have p1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + f * x ^ 2) (e := q + -1) (r := P.pow (d + f * x ^ 2) q * ((d + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + f * x ^ 2) (e := q + -1 * 1) (r := P.pow (d + f * x ^ 2) q * ((d + f * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + f * x ^ 2) (e := q + -1 * 1 + -1) (r := P.pow (d + f * x ^ 2) q * (((d + f * x ^ 2)) ^ 2)⁻¹) (1) ((-2)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x + c * x ^ 2) p = X0 at *
  generalize P.pow (d + f * x ^ 2) q = X1 at *
  generalize eT0 : a + b * x + c * x ^ 2 = Y0 at *
  generalize eT1 : d + f * x ^ 2 = Y1 at *
  generalize eD0 : b ^ 2 + -1 * 4 * a * c = D0 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule009PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
