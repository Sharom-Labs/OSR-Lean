module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules001To020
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

/-! # Rubi section 1.3.1: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_01Rule006PolynomialPowerRewriting_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule006PolynomialPowerRewriting.conditions rubi01_03_01Rule006PolynomialPowerRewriting.body rubi01_03_01Rule006PolynomialPowerRewriting.result rubi01_03_01Rule006PolynomialPowerRewriting.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_03_01Rule006PolynomialPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_01Rule006PolynomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, ⟨p', rfl⟩, c4⟩ := hc
  obtain ⟨hf0, H1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := polynomial_coefficients_of_degree_le_three LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3] at c2 c4
  simp only [hdf, hk0, hk1, hk2, hk3, exists_const, true_and, and_true, and_self] at c2 c4
  have hT : (k2 + k3 * x) * (k1 + k3 * x ^ 2) = k3 * I.ext.fn "Px" [x] := by
    rw [hv x]
    linear_combination c4
  have hUV : (k2 + k3 * x) * (k1 + k3 * x ^ 2) ≠ 0 := by
    rw [hT]
    exact mul_ne_zero c2 H1n
  have hU := left_ne_zero_of_mul hUV
  have hV := right_ne_zero_of_mul hUV
  have hZ : I.ext.fn "Px" [x] ^ (p' : ℤ) = (k3 ^ (p' : ℤ))⁻¹ * ((k2 + k3 * x) ^ (p' : ℤ) * (k1 + k3 * x ^ 2) ^ (p' : ℤ)) := by
    rw [← mul_zpow, hT, mul_zpow, inv_mul_cancel_left₀ (zpow_ne_zero _ c2)]
  have p1 := L.pow_eq_of_zpow_eq (v := I.ext.fn "Px" [x]) (e := (p' : 𝕜)) (r := (I.ext.fn "Px" [x]) ^ (p')) (p') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢
  have p2 := L.pow_eq_of_zpow_eq (v := I.ext.fn "Px" [x]) (e := (p' : 𝕜) + -1) (r := ((I.ext.fn "Px" [x]) ^ (p') * ((I.ext.fn "Px" [x]))⁻¹)) (p' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := k3) (e := (p' : 𝕜)) (r := (k3) ^ (p')) (p') c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := k2 + k3 * x) (e := (p' : 𝕜)) (r := (k2 + k3 * x) ^ (p')) (p') hU
      (by push_cast; ring) (by simp only [zpow_add₀ hU, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := k2 + k3 * x) (e := (p' : 𝕜) + -1) (r := ((k2 + k3 * x) ^ (p') * ((k2 + k3 * x))⁻¹)) (p' + (-1)) hU
      (by push_cast; ring) (by simp only [zpow_add₀ hU, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := k1 + k3 * x ^ 2) (e := (p' : 𝕜)) (r := (k1 + k3 * x ^ 2) ^ (p')) (p') hV
      (by push_cast; ring) (by simp only [zpow_add₀ hV, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := k1 + k3 * x ^ 2) (e := (p' : 𝕜) + -1) (r := ((k1 + k3 * x ^ 2) ^ (p') * ((k1 + k3 * x ^ 2))⁻¹)) (p' + (-1)) hV
      (by push_cast; ring) (by simp only [zpow_add₀ hV, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (p') H1n
  have z1 := zpow_ne_zero (p') c2
  have z2 := zpow_ne_zero (p') hU
  have z3 := zpow_ne_zero (p') hV
  simp only [hZ, hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, z0, z1, z2, z3, H1, H1n, c1, c2, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (I.ext.fn "Px" [x]) ^ (p') = Z0 at *
  generalize (k3) ^ (p') = Z1 at *
  generalize (k2 + k3 * x) ^ (p') = Z2 at *
  generalize (k1 + k3 * x ^ 2) ^ (p') = Z3 at *
  field_simp

theorem rubi01_03_01Rule006PolynomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule006PolynomialPowerRewriting.heads rubi01_03_01Rule006PolynomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule006PolynomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_01Rule006PolynomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_01Rule006PolynomialPowerRewriting.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule006PolynomialPowerRewriting.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule006PolynomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_03_01Rule006PolynomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule006PolynomialPowerRewriting.heads rubi01_03_01Rule006PolynomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule006PolynomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_01Rule006PolynomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_01Rule006PolynomialPowerRewriting.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule006PolynomialPowerRewriting.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule006PolynomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_03_01Rule009PolynomialPowerRewriting_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Rule009PolynomialPowerRewriting.conditions rubi01_03_01Rule009PolynomialPowerRewriting.body rubi01_03_01Rule009PolynomialPowerRewriting.result rubi01_03_01Rule009PolynomialPowerRewriting.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_03_01Rule009PolynomialPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_01Rule009PolynomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, ⟨p', rfl⟩, c4⟩ := hc
  obtain ⟨hf0, H1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := polynomial_coefficients_of_degree_le_three LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3] at c2 c4
  simp only [hdf, hk0, hk1, hk2, hk3, exists_const, true_and, and_true, and_self] at c2 c4
  have hT : (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) *
      (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ 2 =
      4 * (k2 ^ 2 + -1 * 3 * k1 * k3) ^ 3 * I.ext.fn "Px" [x] := by
    rw [hv x]
    linear_combination (-27 * k0 * k3 ^ 2 - 27 * k1 * k3 ^ 2 * x + k2 ^ 3 + 9 * k2 ^ 2 * k3 * x) * c4
  have hUV : (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) * (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ 2 ≠ 0 := by
    rw [hT]
    exact mul_ne_zero (mul_ne_zero (OfNat.ofNat_ne_zero 4) (pow_ne_zero 3 c2)) H1n
  have hU := left_ne_zero_of_mul hUV
  have hV := (pow_ne_zero_iff two_ne_zero).1 (right_ne_zero_of_mul hUV)
  have h4 : (4 : 𝕜) ≠ 0 := OfNat.ofNat_ne_zero 4
  have hW : (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p' : ℤ) * ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p' : ℤ)) ^ 2 = 4 ^ (p' : ℤ) * ((k2 ^ 2 + -1 * 3 * k1 * k3) ^ (p' : ℤ)) ^ 3 * I.ext.fn "Px" [x] ^ (p' : ℤ) := by
    have h := congrArg (fun w => w ^ (p' : ℤ)) hT
    have e : ∀ (w : 𝕜) (n : ℕ), (w ^ n) ^ (p' : ℤ) = (w ^ (p' : ℤ)) ^ n := fun w n => by
      rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
    simpa only [mul_zpow, e] using h
  have hZ : I.ext.fn "Px" [x] ^ (p' : ℤ) = (4 ^ (p' : ℤ) * ((k2 ^ 2 + -1 * 3 * k1 * k3) ^ (p' : ℤ)) ^ 3)⁻¹ * ((k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p' : ℤ) * ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p' : ℤ)) ^ 2) := by
    rw [hW, inv_mul_cancel_left₀ (mul_ne_zero (zpow_ne_zero _ h4) (pow_ne_zero 3 (zpow_ne_zero _ c2)))]
  have p1 := L.pow_eq_of_zpow_eq (v := I.ext.fn "Px" [x]) (e := (p' : 𝕜)) (r := (I.ext.fn "Px" [x]) ^ (p')) (p') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢
  have p2 := L.pow_eq_of_zpow_eq (v := I.ext.fn "Px" [x]) (e := (p' : 𝕜) + -1) (r := ((I.ext.fn "Px" [x]) ^ (p') * ((I.ext.fn "Px" [x]))⁻¹)) (p' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := 4) (e := (p' : 𝕜)) (r := (4) ^ (p')) (p') h4
      (by push_cast; ring) (by simp only [zpow_add₀ h4, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := k2 ^ 2 + -1 * 3 * k1 * k3) (e := 3 * (p' : 𝕜)) (r := ((k2 ^ 2 + -1 * 3 * k1 * k3) ^ (p')) ^ 3) ((3) * (p')) c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2, zpow_mul' (k2 ^ 2 + -1 * 3 * k1 * k3) (3) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (e := (p' : 𝕜)) (r := (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p')) (p') hU
      (by push_cast; ring) (by simp only [zpow_add₀ hU, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (e := (p' : 𝕜) + -1) (r := ((k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p') * ((k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x))⁻¹)) (p' + (-1)) hU
      (by push_cast; ring) (by simp only [zpow_add₀ hU, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (e := 2 * (p' : 𝕜)) (r := ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p')) ^ 2) ((2) * (p')) hV
      (by push_cast; ring) (by simp only [zpow_add₀ hV, zpow_mul' (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (2) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (e := 2 * (p' : 𝕜) + -1) (r := (((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p')) ^ 2 * ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x))⁻¹)) ((2) * (p') + (-1)) hV
      (by push_cast; ring) (by simp only [zpow_add₀ hV, zpow_mul' (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (2) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (p') H1n
  have z1 := zpow_ne_zero (p') h4
  have z2 := zpow_ne_zero (p') c2
  have z3 := zpow_ne_zero (p') hU
  have z4 := zpow_ne_zero (p') hV
  simp only [hZ, hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, z1, z2, z3, z4, H1, H1n, c1, c2, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (I.ext.fn "Px" [x]) ^ (p') = Z0 at *
  generalize (4 : 𝕜) ^ (p') = Z1 at *
  generalize (k2 ^ 2 + -1 * 3 * k1 * k3) ^ (p') = Z2 at *
  generalize (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p') = Z3 at *
  generalize (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p') = Z4 at *
  field_simp

theorem rubi01_03_01Rule009PolynomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule009PolynomialPowerRewriting.heads rubi01_03_01Rule009PolynomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule009PolynomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_01Rule009PolynomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_01Rule009PolynomialPowerRewriting.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule009PolynomialPowerRewriting.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule009PolynomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_03_01Rule009PolynomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule009PolynomialPowerRewriting.heads rubi01_03_01Rule009PolynomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule009PolynomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_01Rule009PolynomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_03_01Rule009PolynomialPowerRewriting.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule009PolynomialPowerRewriting.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule009PolynomialPowerRewriting.heads]) _ rfl)⟩

end OSR.Rubi
