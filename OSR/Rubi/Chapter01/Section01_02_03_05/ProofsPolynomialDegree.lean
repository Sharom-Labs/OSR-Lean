module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules009To024AndVersion4_16Rule010
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialEvenDivision
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.5: reductions that lower the degree of a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.conditions (undefinedAtZerosOf rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.body rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.excluded) rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.result rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨c1, c2, ⟨s1, h1⟩, rfl, c5, ⟨⟨_, e0⟩, c6⟩⟩ := hc
  obtain ⟨n', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨⟨H1, hf0⟩, ⟨⟨H2, H3⟩, H4⟩⟩, hx0⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, true_and] at e0 c6
  have hfn := isPolynomialFunction_comp_pow hf n'
  dsimp only at hfn
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hfn e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c6
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜)) (r := (x) ^ ((n' : ℤ))) ((n' : ℤ)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H3 H3n H3v H4 H4n H4v
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜)) (r := ((x) ^ ((n' : ℤ))) ^ 2) ((2) * ((n' : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H1 H1n H1v H4 H4n H4v
  have p3 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ ((n' : ℤ)) * ((x))⁻¹)) ((n' : ℤ) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + -1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p * ((a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2))⁻¹) (1) ((-1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) + -1) (r := (((x) ^ ((n' : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((n' : ℤ)) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹ * (x))) ((N : ℤ) + (-2) * ((n' : ℤ)) + (1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1 + -1) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹)) ((N : ℤ) + (-2) * ((n' : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + 1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p * (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2)) (1) ((1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p) (1) ((0)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜)) (r := (x) ^ ((N : ℤ))) ((N : ℤ)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * ((x))⁻¹)) ((N : ℤ) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜)) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹)) ((N : ℤ) + (-2) * ((n' : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹ * ((x))⁻¹)) ((N : ℤ) + (-2) * ((n' : ℤ)) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * (n' : 𝕜)) (r := ((x) ^ ((N : ℤ)) * ((x) ^ ((n' : ℤ)))⁻¹)) ((N : ℤ) + -((n' : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * (n' : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * ((x) ^ ((n' : ℤ)))⁻¹ * ((x))⁻¹)) ((N : ℤ) + -((n' : ℤ)) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) hx0
  have z1 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, z0, z1, H1, H4, H3, H4v, H1n, H4n, H3n, c1, c2, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p = X0 at *
  generalize (x) ^ ((n' : ℤ)) = Z0 at *
  generalize (x) ^ ((N : ℤ)) = Z1 at *
  generalize eT0 : a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2 = Y0 at *
  generalize eD0 : (N : 𝕜) + 2 * (n' : 𝕜) * p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)⟩⟩

end OSR.Rubi
