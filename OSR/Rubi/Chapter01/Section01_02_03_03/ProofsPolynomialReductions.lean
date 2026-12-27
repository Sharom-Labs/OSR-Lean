module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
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

/-! # Rubi section 1.2.3.3: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction.body rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction.result rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, c2, c3, c4, ⟨n', rfl⟩, ⟨p', rfl⟩⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨⟨H3, H4⟩, H5⟩⟩ := hF
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜)) (r := (x) ^ (n')) (n') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v H4 H4n H4v H5 H5n H5v
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜)) (r := ((x) ^ (n')) ^ 2) ((2) * (n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H5 H5n H5v
  have p3 := L.pow_eq_of_zpow_eq (v := a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) (e := (p' : 𝕜)) (r := (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) ^ (p')) (p') H5n
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p3.1, p3.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H4 H4n H4v
  have p4 := L.shift (v := d + e * (x) ^ (n')) (e := q + -1) (r := P.pow (d + e * (x) ^ (n')) q * ((d + e * (x) ^ (n')))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ (n') * ((x))⁻¹)) (n' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) (e := (p' : 𝕜) + -1) (r := ((a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) ^ (p') * ((a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2))⁻¹)) (p' + (-1)) H5n
      (by push_cast; ring) (by simp only [zpow_add₀ H5n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) + -1) (r := (((x) ^ (n')) ^ 2 * ((x))⁻¹)) ((2) * (n') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := c) (e := (p' : 𝕜)) (r := (c) ^ (p')) (p') c4
      (by push_cast; ring) (by simp only [zpow_add₀ c4, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹ * (x))) ((2) * (n' * p') + -(n') + (1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1 + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹)) ((2) * (n' * p') + -(n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.shift (v := d + e * (x) ^ (n')) (e := q + 1) (r := P.pow (d + e * (x) ^ (n')) q * (d + e * (x) ^ (n'))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.shift (v := d + e * (x) ^ (n')) (e := q + 1 + -1) (r := P.pow (d + e * (x) ^ (n')) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜)) (r := ((x) ^ (n' * p')) ^ 2) ((2) * (n' * p')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x))⁻¹)) ((2) * (n' * p') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜)) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹)) ((2) * (n' * p') + -(n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p16 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹ * ((x))⁻¹)) ((2) * (n' * p') + -(n') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have z0 := zpow_ne_zero (n') H1n
  have z1 := zpow_ne_zero (p') H5n
  have z2 := zpow_ne_zero (p') c4
  have z3 := zpow_ne_zero (n' * p') H1n
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, z0, z1, z2, z3, H2, H1, H5, H4, H2v, H2n, H1n, H5n, H4n, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * (x) ^ (n')) q = X0 at *
  generalize (x) ^ (n') = Z0 at *
  generalize (a + b * (x) ^ (n') + c * ((x) ^ (n')) ^ 2) ^ (p') = Z1 at *
  generalize (c) ^ (p') = Z2 at *
  generalize (x) ^ (n' * p') = Z3 at *
  generalize eT0 : d + e * (x) ^ (n') = Y0 at *
  generalize eD0 : 2 * (n' : 𝕜) * (p' : 𝕜) + (n' : 𝕜) * q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction .real :=
  rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule039TwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule039TwoBinomialPowersReduction.conditions rubi01_02_03_03Rule039TwoBinomialPowersReduction.body rubi01_02_03_03Rule039TwoBinomialPowersReduction.result rubi01_02_03_03Rule039TwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule039TwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule039TwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, c2, c3, c4, ⟨n', rfl⟩, ⟨p', rfl⟩⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩⟩ := hF
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜)) (r := (x) ^ (n')) (n') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v H3 H3n H3v H4 H4n H4v
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜)) (r := ((x) ^ (n')) ^ 2) ((2) * (n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p2.1, p2.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H4 H4n H4v
  have p3 := L.pow_eq_of_zpow_eq (v := a + c * ((x) ^ (n')) ^ 2) (e := (p' : 𝕜)) (r := (a + c * ((x) ^ (n')) ^ 2) ^ (p')) (p') H4n
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p3.1, p3.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v H3 H3n H3v
  have p4 := L.shift (v := d + e * (x) ^ (n')) (e := q + -1) (r := P.pow (d + e * (x) ^ (n')) q * ((d + e * (x) ^ (n')))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := x) (e := (n' : 𝕜) + -1) (r := ((x) ^ (n') * ((x))⁻¹)) (n' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := a + c * ((x) ^ (n')) ^ 2) (e := (p' : 𝕜) + -1) (r := ((a + c * ((x) ^ (n')) ^ 2) ^ (p') * ((a + c * ((x) ^ (n')) ^ 2))⁻¹)) (p' + (-1)) H4n
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) + -1) (r := (((x) ^ (n')) ^ 2 * ((x))⁻¹)) ((2) * (n') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := c) (e := (p' : 𝕜)) (r := (c) ^ (p')) (p') c4
      (by push_cast; ring) (by simp only [zpow_add₀ c4, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹ * (x))) ((2) * (n' * p') + -(n') + (1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + 1 + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹)) ((2) * (n' * p') + -(n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.shift (v := d + e * (x) ^ (n')) (e := q + 1) (r := P.pow (d + e * (x) ^ (n')) q * (d + e * (x) ^ (n'))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.shift (v := d + e * (x) ^ (n')) (e := q + 1 + -1) (r := P.pow (d + e * (x) ^ (n')) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜)) (r := ((x) ^ (n' * p')) ^ 2) ((2) * (n' * p')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p14 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x))⁻¹)) ((2) * (n' * p') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p15 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜)) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹)) ((2) * (n' * p') + -(n')) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p16 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (n' : 𝕜) * (p' : 𝕜) + -1 * (n' : 𝕜) + -1) (r := (((x) ^ (n' * p')) ^ 2 * ((x) ^ (n'))⁻¹ * ((x))⁻¹)) ((2) * (n' * p') + -(n') + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) (n' * p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have z0 := zpow_ne_zero (n') H1n
  have z1 := zpow_ne_zero (p') H4n
  have z2 := zpow_ne_zero (p') c4
  have z3 := zpow_ne_zero (n' * p') H1n
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, z0, z1, z2, z3, H2, H1, H4, H3, H2v, H2n, H1n, H4n, H3n, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * (x) ^ (n')) q = X0 at *
  generalize (x) ^ (n') = Z0 at *
  generalize (a + c * ((x) ^ (n')) ^ 2) ^ (p') = Z1 at *
  generalize (c) ^ (p') = Z2 at *
  generalize (x) ^ (n' * p') = Z3 at *
  generalize eT0 : d + e * (x) ^ (n') = Y0 at *
  generalize eD0 : 2 * (n' : 𝕜) * (p' : 𝕜) + (n' : 𝕜) * q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_03_03Rule039TwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule039TwoBinomialPowersReduction .real :=
  rubi01_02_03_03Rule039TwoBinomialPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule039TwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule039TwoBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule039TwoBinomialPowersReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
