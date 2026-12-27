module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules001To022AndUnreleasedRule022AndVersion4_16Rules011To019
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialEvenDivision
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.6: reductions that lower the degree of a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.body rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.result rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨c1, c2, ⟨s1, h1⟩, rfl, c5, c6, ⟨⟨_, e0⟩, c7⟩⟩ := hc
  obtain ⟨n', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, ⟨H2, hf0⟩⟩, ⟨⟨H3, H4⟩, H5⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, true_and] at e0 c7
  have hfn := isPolynomialFunction_comp_pow hf n'
  dsimp only at hfn
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hfn e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c7
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜)) (r := (x) ^ ((n' : ℤ))) ((n' : ℤ)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H4 H4n H4v H5 H5n H5v
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜)) (r := ((x) ^ ((n' : ℤ))) ^ 2) ((2) * ((n' : ℤ))) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H5 H5n H5v
  have p3 := L.shift (v := d * x) (e := m + -1) (r := P.pow (d * x) m * ((d * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ ((n' : ℤ)) * ((x))⁻¹)) ((n' : ℤ) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + -1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p * ((a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2))⁻¹) (1) ((-1)) H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) + -1) (r := (((x) ^ ((n' : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((n' : ℤ)) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d * x) (e := m + (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1) (r := P.pow (d * x) m * ((d * x) ^ ((N : ℤ)) * (((d * x) ^ ((n' : ℤ))) ^ 2)⁻¹ * (d * x))) (1) ((N : ℤ) + (-2) * ((n' : ℤ)) + (1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (d * x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d * x) (e := m + (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1 + -1) (r := P.pow (d * x) m * ((d * x) ^ ((N : ℤ)) * (((d * x) ^ ((n' : ℤ))) ^ 2)⁻¹)) (1) ((N : ℤ) + (-2) * ((n' : ℤ))) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (d * x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + 1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p * (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2)) (1) ((1)) H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p) (1) ((0)) H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := d) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1) (r := ((d) ^ ((N : ℤ)) * (((d) ^ ((n' : ℤ))) ^ 2)⁻¹ * (d))) ((N : ℤ) + (-2) * ((n' : ℤ)) + (1)) H1l
      (by push_cast; ring) (by simp only [zpow_add₀ H1l, zpow_mul' (d) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜)) (r := (x) ^ ((N : ℤ))) ((N : ℤ)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * ((x))⁻¹)) ((N : ℤ) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜)) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹)) ((N : ℤ) + (-2) * ((n' : ℤ))) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * 2 * (n' : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * (((x) ^ ((n' : ℤ))) ^ 2)⁻¹ * ((x))⁻¹)) ((N : ℤ) + (-2) * ((n' : ℤ)) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (-2) ((n' : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p16 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * (n' : 𝕜)) (r := ((x) ^ ((N : ℤ)) * ((x) ^ ((n' : ℤ)))⁻¹)) ((N : ℤ) + -((n' : ℤ))) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p17 := L.pow_eq_of_zpow_eq (v := x) (e := (N : 𝕜) + -1 * (n' : 𝕜) + -1) (r := ((x) ^ ((N : ℤ)) * ((x) ^ ((n' : ℤ)))⁻¹ * ((x))⁻¹)) ((N : ℤ) + -((n' : ℤ)) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have m0 := mul_zpow d x ((N : ℤ))
  have m1 := mul_zpow d x ((n' : ℤ))
  have z0 := zpow_ne_zero ((n' : ℤ)) H1r
  have z1 := zpow_ne_zero ((N : ℤ)) H1l
  have z2 := zpow_ne_zero ((N : ℤ)) H1r
  have z3 := zpow_ne_zero ((n' : ℤ)) H1l
  simp only [hdf, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, m0, m1, z0, z1, z2, z3, H1, H2, H5, H4, H1v, H5v, H1n, H2n, H5n, H4n, c1, c2, c5, c6, c7, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2) p = X0 at *
  generalize P.pow (d * x) m = X1 at *
  generalize (x) ^ ((n' : ℤ)) = Z0 at *
  generalize (d) ^ ((N : ℤ)) = Z1 at *
  generalize (x) ^ ((N : ℤ)) = Z2 at *
  generalize (d) ^ ((n' : ℤ)) = Z3 at *
  generalize eT0 : a + b * (x) ^ ((n' : ℤ)) + c * ((x) ^ ((n' : ℤ))) ^ 2 = Y0 at *
  generalize eD0 : m + (N : 𝕜) + 2 * (n' : 𝕜) * p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.body rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.result rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "n" = n, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, rfl, c2, c3, ⟨⟨_, e0⟩, c4⟩, ⟨n', rfl⟩⟩ := hc
  obtain ⟨⟨⟨H1, hf0⟩, H2⟩, ⟨⟨H3, H4⟩, H5⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H2l := left_ne_zero_of_mul H2n
  have H2r := right_ne_zero_of_mul H2n
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c4
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜)) (r := (x) ^ (n')) (n') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v H4 H4n H4v H5 H5n H5v
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜)) (r := ((x) ^ (n')) ^ 2) ((2) * (n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H5 H5n H5v
  have p3 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ (n') * ((x))⁻¹)) (n' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d * x) (e := m + -1) (r := P.pow (d * x) m * ((d * x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) (e := p + -1) (r := P.pow (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) p * ((a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2))⁻¹) (1) ((-1)) H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) + -1) (r := (((x) ^ (n')) ^ 2 * ((x))⁻¹)) ((2) * (n') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d * x) (e := m + (n' : 𝕜) * (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1) (r := P.pow (d * x) m * ((d * x) ^ ((N : ℤ) * n') * (((d * x) ^ (n')) ^ 2)⁻¹ * (d * x))) (1) ((N : ℤ) * n' + (-2) * (n') + (1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_mul' (d * x) (-2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d * x) (e := m + (n' : 𝕜) * (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1 + -1) (r := P.pow (d * x) m * ((d * x) ^ ((N : ℤ) * n') * (((d * x) ^ (n')) ^ 2)⁻¹)) (1) ((N : ℤ) * n' + (-2) * (n')) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_mul' (d * x) (-2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) (e := p + 1) (r := P.pow (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) p * (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2)) (1) ((1)) H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) p) (1) ((0)) H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := d) (e := (n' : 𝕜) * (N : 𝕜) + -1 * 2 * (n' : 𝕜) + 1) (r := ((d) ^ ((N : ℤ) * n') * (((d) ^ (n')) ^ 2)⁻¹ * (d))) ((N : ℤ) * n' + (-2) * (n') + (1)) H2l
      (by push_cast; ring) (by simp only [zpow_add₀ H2l, zpow_mul' (d) (-2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) * (N : 𝕜)) (r := (x) ^ ((N : ℤ) * n')) ((N : ℤ) * n') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) * (N : 𝕜) + -1) (r := ((x) ^ ((N : ℤ) * n') * ((x))⁻¹)) ((N : ℤ) * n' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) * ((N : 𝕜) + -1 * 2)) (r := ((x) ^ ((N : ℤ) * n') * (((x) ^ (n')) ^ 2)⁻¹)) ((N : ℤ) * n' + (-2) * (n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (-2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) * ((N : 𝕜) + -1 * 2) + -1) (r := ((x) ^ ((N : ℤ) * n') * (((x) ^ (n')) ^ 2)⁻¹ * ((x))⁻¹)) ((N : ℤ) * n' + (-2) * (n') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (-2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p16 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) * ((N : 𝕜) + -1 * 1)) (r := ((x) ^ ((N : ℤ) * n') * ((x) ^ (n'))⁻¹)) ((N : ℤ) * n' + -(n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p17 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) * ((N : 𝕜) + -1 * 1) + -1) (r := ((x) ^ ((N : ℤ) * n') * ((x) ^ (n'))⁻¹ * ((x))⁻¹)) ((N : ℤ) * n' + -(n') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have m0 := mul_zpow d x ((N : ℤ) * n')
  have m1 := mul_zpow d x (n')
  have z0 := zpow_ne_zero (n') H2r
  have z1 := zpow_ne_zero ((N : ℤ) * n') H2l
  have z2 := zpow_ne_zero ((N : ℤ) * n') H1n
  have z3 := zpow_ne_zero (n') H2l
  simp only [hdf, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, m0, m1, z0, z1, z2, z3, H1, H2, H5, H4, H2v, H5v, H1n, H2n, H5n, H4n, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) p = X0 at *
  generalize P.pow (d * x) m = X1 at *
  generalize (x) ^ (n') = Z0 at *
  generalize (d) ^ ((N : ℤ) * n') = Z1 at *
  generalize (x) ^ ((N : ℤ) * n') = Z2 at *
  generalize (d) ^ (n') = Z3 at *
  generalize I.ext.fn "Px" [x] = Q at *
  generalize eT0 : a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2 = Y0 at *
  generalize eD0 : m + (n' : 𝕜) * (2 * p + (N : 𝕜)) + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
