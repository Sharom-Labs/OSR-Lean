module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_11.StatedRules002To010
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.2.11: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.body rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.result rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hdf
  have p1 := L.shift (v := c * x) (e := m + (N : 𝕜) + -1 * 1) (r := P.pow (c * x) m * ((c * x) ^ (N : ℤ) * (c * x)⁻¹)) (1) ((N : ℤ) + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := c * x) (e := m + (N : 𝕜) + -1 * 1 + -1) (r := P.pow (c * x) m * ((c * x) ^ (N : ℤ) * ((c * x) ^ 2)⁻¹)) (1) ((N : ℤ) + (-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := c) (e := (N : 𝕜) + -1 * 1) (r := ((c) ^ (N : ℤ) * (c)⁻¹)) ((N : ℤ) + (-1)) c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2 (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := c * x) (e := m + -1) (r := P.pow (c * x) m * ((c * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜)) (r := ((x) ^ (N : ℤ))) ((N : ℤ) + (0)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1) (r := ((x) ^ (N : ℤ) * (x)⁻¹)) ((N : ℤ) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 2) (r := ((x) ^ (N : ℤ) * ((x) ^ 2)⁻¹)) ((N : ℤ) + (-2)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 2 + -1) (r := ((x) ^ (N : ℤ) * ((x) ^ 3)⁻¹)) ((N : ℤ) + (-3)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r (N : ℤ) (-3), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN]
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have m0 := mul_zpow c x (N : ℤ)
  have z0 := zpow_ne_zero (N : ℤ) c2
  have z1 := zpow_ne_zero (N : ℤ) H1r
  simp only [hdf, hN, hK, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, m0, z0, z1, H1, H2, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (c * x) m = X0, P.pow (a + b * x ^ 2) p = X1 at *
  generalize (c) ^ (N : ℤ) = Z0, (x) ^ (N : ℤ) = Z1, I.ext.fn "Pq" [x] = Q at *
  generalize eD0 : P.pow c ((N : 𝕜) + -1 * 1) = D0 at *
  generalize eD1 : m + (N : 𝕜) + 2 * p + 1 = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.body rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.result rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hf (a) (0) (b)
      (g := ⟨fun v => a + b * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk hdf
  have p1 := L.shift (v := c * x) (e := m + -1) (r := P.pow (c * x) m * ((c * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := c * x) (e := m + -1 * 1) (r := P.pow (c * x) m * ((c * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := c * x) (e := m + -1 * 1 + -1) (r := P.pow (c * x) m * (((c * x) ^ 2)⁻¹)) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, hk, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (c * x) m = X0, P.pow (a + b * x ^ 2) p = X1 at *
  generalize q x = Q at *
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eD0
  ring

theorem rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.body rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.result rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hf (a) (0) (b)
      (g := ⟨fun v => a + b * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk hdf
  have p1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * ((c * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := c * x) (e := m + -1) (r := P.pow (c * x) m * ((c * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, hk, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (c * x) m = X0, P.pow (a + b * x ^ 2) p = X1 at *
  generalize q x = Q at *
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eD0
  ring

theorem rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.body rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.result rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (0) (c)
      (g := ⟨fun v => c * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  have p1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * ((c * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := c * x) (e := m + -1) (r := P.pow (c * x) m * ((c * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (c * x) m = X0, P.pow (a + b * x ^ 2) p = X1 at *
  generalize q x = Q at *
  generalize eD0 : m + 1 = D0 at *
  field_simp
  subst eD0
  ring

theorem rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.conditions rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.body rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.result rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, ⟨⟨⟨_, e0⟩, _⟩, c2⟩⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c2
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hdf
  have p1 := L.pow_eq_of_zpow_eq (v := c) (e := (N : 𝕜)) (r := ((c) ^ (N : ℤ))) ((N : ℤ) + (0)) c1
      (by push_cast; ring) (by simp only [zpow_add₀ c1 (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := c * x) (e := m + (N : 𝕜)) (r := P.pow (c * x) m * ((c * x) ^ (N : ℤ))) (1) ((N : ℤ) + (0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := c * x) (e := m + (N : 𝕜) + -1) (r := P.pow (c * x) m * ((c * x) ^ (N : ℤ) * (c * x)⁻¹)) (1) ((N : ℤ) + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := c * x) (e := m + -1) (r := P.pow (c * x) m * ((c * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := c * x) (e := (N : 𝕜)) (r := ((c * x) ^ (N : ℤ))) ((N : ℤ) + (0)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := c * x) (e := (N : 𝕜) + -1) (r := ((c * x) ^ (N : ℤ) * (c * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN]
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have m0 := mul_zpow c x (N : ℤ)
  have z0 := zpow_ne_zero (N : ℤ) H1l
  have z1 := zpow_ne_zero (N : ℤ) H1r
  simp only [hdf, hN, hK, p1, p2, p3, p4, p5, p6, p7, m0, z0, z1, H1, H2, c1, c2, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff]
  generalize P.pow (c * x) m = X0, P.pow (a + b * x ^ 2) p = X1 at *
  generalize (c) ^ (N : ℤ) = Z0, (x) ^ (N : ℤ) = Z1, I.ext.fn "Pq" [x] = Q at *
  generalize eD0 : P.pow c (N : 𝕜) = D0 at *
  field_simp
  subst eD0
  ring

theorem rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion.heads]) _ rfl)⟩

end OSR.Rubi
