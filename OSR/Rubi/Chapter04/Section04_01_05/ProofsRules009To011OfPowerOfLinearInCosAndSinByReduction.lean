module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions whose integrand is a monomial in two functions -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction.conditions rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction.body rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction.result rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * (I.sin (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1 + -1)
      (r := P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * ((a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (c + d * x)) (e := n + -1 * 1 + -1) (r := (P.pow (I.sin
      (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x) ^ 2)⁻¹) (-1) (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hx1 : P.pow (I.sin (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : d * (n + -1 * 1) * ((P.pow (I.sin (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x))⁻¹) ≠ 0 :=
      by
    rw [show d * (n + -1 * 1) * ((P.pow (I.sin (c + d * x)) (-n))⁻¹ * (I.sin (c + d * x))⁻¹) =
        ((n - 1) * d) / (P.pow (I.sin (c + d * x)) (-n) * I.sin (c + d * x)) by
        (generalize P.pow (I.sin (c + d * x)) (-n) = X3 at *; generalize I.sin
          (c + d * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (H1)) (mul_ne_zero ((L.pow_ne H5))
        ((L.pow.ne_zero _ _ H5)))
  refine ⟨⟨hp1.1, hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (inv_ne_zero
      ((L.pow.ne_zero _ _ H5)))⟩, ⟨hp1.1, hp2.1, hn2⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.sin
      (c + d * x)) (-n) * I.sin (c + d * x) ^ 2) / (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)) ^ 2) hq2 ?_
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X2 + b * X1) n = X4 at *
  generalize eD1 : a * X2 + b * X1 = D1 at *
  generalize eD2 : n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction.conditions rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction.body rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction.result rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * (I.cos (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1 * 1 + -1)
      (r := P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * ((a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.cos (c + d * x)) (e := n + -1 * 1 + -1) (r := (P.pow (I.cos
      (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x) ^ 2)⁻¹) (-1) (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hx1 : P.pow (I.cos (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hx2 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : d * (n + -1 * 1) * ((P.pow (I.cos (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x))⁻¹) ≠ 0 :=
      by
    rw [show d * (n + -1 * 1) * ((P.pow (I.cos (c + d * x)) (-n))⁻¹ * (I.cos (c + d * x))⁻¹) =
        ((n - 1) * d) / (P.pow (I.cos (c + d * x)) (-n) * I.cos (c + d * x)) by
        (generalize P.pow (I.cos (c + d * x)) (-n) = X3 at *; generalize I.cos
          (c + d * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (H1)) (mul_ne_zero ((L.pow_ne H5))
        ((L.pow.ne_zero _ _ H5)))
  refine ⟨⟨hp1.1, hp2.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (inv_ne_zero
      ((L.pow.ne_zero _ _ H5)))⟩, ⟨hp1.1, hp2.1, hn2⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * (a ^ 2 + b ^ 2)) / (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ 2)
      (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * (I.sin (c + d * x) - 1) * (I.sin (c + d * x) + 1))) / (a * I.cos
      (c + d * x) + b * I.sin (c + d * x)) ^ 2) hq2 ?_
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X1 + b * X2) n = X4 at *
  generalize eD1 : a * X1 + b * X2 = D1 at *
  generalize eD2 : n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction.conditions rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction.body rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction.result rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := I.sin (c + d * x)) (e := n) (r := (P.pow (I.sin (c + d * x)) (-n))⁻¹)
      (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := I.sin (c + d * x)) (e := n + -1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * (I.sin (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + 1) (r := P.pow
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := I.sin (c + d * x)) (e := n + 1) (r := (P.pow (I.sin (c + d * x))
      (-n))⁻¹ * I.sin (c + d * x)) (-1) 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : n ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hx1 : P.pow (I.sin (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn2 : 2 * b * d * n * (P.pow (I.sin (c + d * x)) (-n))⁻¹ ≠ 0 := by
    rw [show 2 * b * d * n * (P.pow (I.sin (c + d * x)) (-n))⁻¹ = (2 * b * d * n) / (P.pow (I.sin
        (c + d * x)) (-n)) by
        (generalize P.pow (I.sin (c + d * x)) (-n) = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H1)) (hn1))
        ((L.pow_ne H5))
  refine ⟨⟨hp4.1, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H6,
      hp1.1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.sin
      (c + d * x)) (-n) * I.sin (c + d * x))) / (2 * b * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)))) hq2 ?_
  have hx2 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X2 + b * X1) n = X4 at *
  generalize eD1 : a * X2 + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
