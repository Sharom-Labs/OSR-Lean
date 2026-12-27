module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_07.StatedRules001To032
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

/-! # Rubi section 1.2.1.7: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.conditions rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.body rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.result rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have ha : a = d * (b * e - c * d) / e ^ 2 := by
    field_simp
    linear_combination c1
  have hnz : ∃ v, a * e + c * d * v ≠ 0 := by
    by_contra h
    push Not at h
    have h0 := h 0
    have h1 := h 1
    have h2 : c = 0 := by
      have : c * d = 0 := by linear_combination h1 - h0
      exact (mul_eq_zero.1 this).resolve_right c5
    subst h2
    have h3 : a = 0 := by
      have : a * e = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_right c2
    subst h3
    have h4 : b = 0 := by
      have : b * (d * e) = 0 := by linear_combination -c1
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero c5 c2)
    subst h4
    exact c4 (by ring)
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (a*e) (c*d)
      (g := ⟨fun v => a * e + c * d * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) hnz
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  have p1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * (((d + e * x) ^ 2)⁻¹)) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, c3, c4, c5, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0, P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize q x = Q at *
  obtain ⟨T, rfl⟩ : ∃ T, b = (T + 2 * c * d) / e := ⟨b * e - 2 * c * d, by field_simp; ring⟩
  have hT : T ≠ 0 := by
    rintro rfl
    apply c4
    rw [ha]
    field_simp
    ring
  have hD : ((T + 2 * c * d) / e) ^ 2 + -1 * 4 * a * c = T ^ 2 / e ^ 2 := by
    rw [ha]
    field_simp
    ring
  simp only [hD]
  subst ha
  field_simp
  ring

theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.conditions rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.body rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.result rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, ⟨⟨_, e0⟩, c4⟩⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c4
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hdf
  have p1 := L.shift (v := d + e * x) (e := m + (N : 𝕜) + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x) ^ (N : ℤ) * (d + e * x)⁻¹)) (1) ((N : ℤ) + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := m + (N : 𝕜) + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ (N : ℤ) * ((d + e * x) ^ 2)⁻¹)) (1) ((N : ℤ) + (-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := e) (e := (N : 𝕜) + -1 * 1) (r := ((e) ^ (N : ℤ) * (e)⁻¹)) ((N : ℤ) + (-1)) c3
      (by push_cast; ring) (by simp only [zpow_add₀ c3 (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := e) (e := (N : 𝕜)) (r := ((e) ^ (N : ℤ))) ((N : ℤ) + (0)) c3
      (by push_cast; ring) (by simp only [zpow_add₀ c3 (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜)) (r := ((d + e * x) ^ (N : ℤ))) ((N : ℤ) + (0)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜) + -1) (r := ((d + e * x) ^ (N : ℤ) * (d + e * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜) + -1 * 2) (r := ((d + e * x) ^ (N : ℤ) * ((d + e * x) ^ 2)⁻¹)) ((N : ℤ) + (-2)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜) + -1 * 2 + -1) (r := ((d + e * x) ^ (N : ℤ) * ((d + e * x) ^ 3)⁻¹)) ((N : ℤ) + (-3)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-3), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN]
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (N : ℤ) H1n
  have z1 := zpow_ne_zero (N : ℤ) c3
  simp only [hdf, hN, hK, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, z0, z1, H1, H2, c1, c2, c3, c4, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0, P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ (N : ℤ) = Z0, (e) ^ (N : ℤ) = Z1, I.ext.fn "Pq" [x] = Q at *
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := by
    field_simp
    linear_combination c1
  generalize eD0 : P.pow e ((N : 𝕜) + -1 * 1) = D0 at *
  generalize eD1 : m + (N : 𝕜) + 2 * p + 1 = D1 at *
  generalize eD2 : P.pow e (N : 𝕜) = D2 at *
  field_simp
  subst eD0 eD1 eD2
  ring

theorem rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_07Rule015LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.conditions rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.body rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.result rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hf (a) (b) (c)
      (g := ⟨fun v => a + b * v + c * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk hdf
  have p1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * (((d + e * x) ^ 2)⁻¹)) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, hk, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0, P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize q x = Q at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule021LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.conditions rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.body rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.result rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hf (a) (b) (c)
      (g := ⟨fun v => a + b * v + c * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk hdf
  have p1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * ((d + e * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, hk, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0, P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize q x = Q at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD0 eD1 eD2
  ring

theorem rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule025LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.conditions rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.body rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.result rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (d) (e)
      (g := ⟨fun v => d + e * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  have p1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * ((d + e * x))) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0, P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize q x = Q at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  field_simp
  subst eD0 eD1
  ring

theorem rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule027LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.conditions rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.body rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.result rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hdf
  have p1 := L.shift (v := d + e * x) (e := m + (N : 𝕜) + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x) ^ (N : ℤ) * (d + e * x)⁻¹)) (1) ((N : ℤ) + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := m + (N : 𝕜) + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ (N : ℤ) * ((d + e * x) ^ 2)⁻¹)) (1) ((N : ℤ) + (-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := e) (e := (N : 𝕜) + -1 * 1) (r := ((e) ^ (N : ℤ) * (e)⁻¹)) ((N : ℤ) + (-1)) c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2 (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := e) (e := (N : 𝕜)) (r := ((e) ^ (N : ℤ))) ((N : ℤ) + (0)) c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2 (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜)) (r := ((d + e * x) ^ (N : ℤ))) ((N : ℤ) + (0)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜) + -1) (r := ((d + e * x) ^ (N : ℤ) * (d + e * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜) + -1 * 2) (r := ((d + e * x) ^ (N : ℤ) * ((d + e * x) ^ 2)⁻¹)) ((N : ℤ) + (-2)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-2), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜) + -1 * 2 + -1) (r := ((d + e * x) ^ (N : ℤ) * ((d + e * x) ^ 3)⁻¹)) ((N : ℤ) + (-3)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-3), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN]
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (N : ℤ) H1n
  have z1 := zpow_ne_zero (N : ℤ) c2
  simp only [hdf, hN, hK, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, z0, z1, H1, H2, c1, c2, c3, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0, P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ (N : ℤ) = Z0, (e) ^ (N : ℤ) = Z1, I.ext.fn "Pq" [x] = Q at *
  generalize eD0 : P.pow e ((N : 𝕜) + -1 * 1) = D0 at *
  generalize eD1 : m + (N : 𝕜) + 2 * p + 1 = D1 at *
  generalize eD2 : P.pow e (N : 𝕜) = D2 at *
  field_simp
  subst eD0 eD1 eD2
  ring

theorem rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_07Rule030LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.conditions rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.body rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.result rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, ⟨⟨⟨_, e0⟩, _⟩, c2⟩⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c2
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hdf
  have p1 := L.pow_eq_of_zpow_eq (v := e) (e := (N : 𝕜)) (r := ((e) ^ (N : ℤ))) ((N : ℤ) + (0)) c1
      (by push_cast; ring) (by simp only [zpow_add₀ c1 (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := m + (N : 𝕜)) (r := P.pow (d + e * x) m * ((d + e * x) ^ (N : ℤ))) (1) ((N : ℤ) + (0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x) (e := m + (N : 𝕜) + -1) (r := P.pow (d + e * x) m * ((d + e * x) ^ (N : ℤ) * (d + e * x)⁻¹)) (1) ((N : ℤ) + (-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜)) (r := ((d + e * x) ^ (N : ℤ))) ((N : ℤ) + (0)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (0), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (N : 𝕜) + -1) (r := ((d + e * x) ^ (N : ℤ) * (d + e * x)⁻¹)) ((N : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n (N : ℤ) (-1), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN]
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (N : ℤ) c1
  have z1 := zpow_ne_zero (N : ℤ) H1n
  simp only [hdf, hN, hK, p1, p2, p3, p4, p5, p6, p7, z0, z1, H1, H2, c1, c2, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0, P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (e) ^ (N : ℤ) = Z0, (d + e * x) ^ (N : ℤ) = Z1, I.ext.fn "Pq" [x] = Q at *
  generalize eD0 : P.pow e (N : 𝕜) = D0 at *
  field_simp
  subst eD0
  ring

theorem rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_01_07Rule032LinearPowerTimesPolynomialTimesQuadraticPowerExpansion.heads]) _ rfl)⟩

end OSR.Rubi
