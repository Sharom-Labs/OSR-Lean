module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real := rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule014TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion.conditions rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion.body rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion.result rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 2) (r := P.pow (f + g * x) n * ((f + g * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule020TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction.conditions rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction.body rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction.result rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨hp2.1, H4⟩, ⟨⟨H3, mul_ne_zero (H1) (H2)⟩, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : a + c * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_real : rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_complex : rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule015LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion.conditions rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion.body rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion.result rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx2 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule021TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + c * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by push_cast; ring) (rfl)
  have hz1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (d + e * x) m * ((d + e * x) ^ k1) ^ 2) 1 (2 * k1) H5 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H2 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 2 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := hz3
  have hp6 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (d + e * x) m * (((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹)) 1 (2 * k1 - 1) H5 rfl
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := 2 * (k1 : 𝕜)) (r := ((d + e * x) ^ k1) ^ 2) (2 * k1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp9 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true]
  refine ⟨⟨⟨H5, H6⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize (a + c * x ^ 2) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated.conditions rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated.body rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated.result rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated_holds_real : rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated.HoldsForAllExponents .real := rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated_holds_complex : rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule019TwoLinearPowersOverQuadraticBinomialUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting.conditions rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting.body rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting.result rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting_holds_real : rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting_holds_complex : rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule024TwoLinearPowersOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction.conditions rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction.body rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction.result rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (m + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + a * e ^ 2) = (m + 1) * (a * e ^ 2 + c * d ^ 2) by ring]
    exact mul_ne_zero (H1) (H2)
  have hn2 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  refine ⟨⟨hp1.1, H4⟩, ⟨⟨hp1.1, hn1⟩, hn2⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + a * e ^ 2 = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_real : rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_complex : rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule017LinearPowerTimesLinearOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion.conditions rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion.body rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion.result rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : c * f ^ 2 + a * g ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H3⟩, ⟨hp1.1, hp2.1⟩, H4⟩, ⟨hn1, hn1⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize eD1 : c * f ^ 2 + a * g ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : a + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
