module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules005To047
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialConstantTerm
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.3.7: more reductions with a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.conditions rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.body rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.result rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨s1, h1⟩ := hc
  obtain ⟨hf0, ⟨⟨H1, R1⟩, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * P.pow x n ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := 0) (0) (Nat.cast_zero.symm)
  dsimp only [Heads.polynomialCoefficient] at hK
  have p1 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  simp only [hdf, hK, L.pow.pow_two, p1, H1, H1v, H1n, V1a, V1b, R1, R1n, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (x) n = X0 at *
  generalize I.root (a + b * P.pow x n) 2 = W0 at *
  field_simp
  ring

theorem rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.conditions rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.body rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.result rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨hf0, ⟨H1, H2⟩⟩ := hF
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨j, hj⟩ := natural_succ LP c1 c2
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := n + -1 * 1) (j) (by linear_combination hj)
  dsimp only [Heads.polynomialCoefficient] at hK
  have p1 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * ((a + b * P.pow x n))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow (x) n * (((x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  simp only [hdf, hK, L.pow.pow_two, p1, p2, p3, p4, H2, H1, H1v, H2v, H2n, H1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize eT0 : a + b * P.pow x n = Y0 at *
  field_simp
  subst eT0
  ring

theorem rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.conditions rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.body rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.result rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  have h2 : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by simpa using L.pow.pow_int 2 (-1)
  simp only [h2, true_or, true_and] at hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, hf0⟩, ⟨H2, H3⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hXn : P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := (L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) (2) (0) H1
      (by ring) (by push_cast; ring) (by simp only [pow_zero, zpow_zero, zpow_ofNat, mul_one])).2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P3" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := polynomial_coefficients_of_degree_le_three LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  have p1 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow (x) (n * 2⁻¹) * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * ((a + b * P.pow x n))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b * P.pow x n) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv (P.pow x (n * 2⁻¹)), hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, p4, p5, H1, H3, H2, H2v, H1v, H3v, H1n, H3n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize P.pow (x) (n * 2⁻¹) = X2 at *
  generalize eT0 : a + b * P.pow x n = Y0 at *
  subst hXn
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
