module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4101r15` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.0.1 #15: lowering `m` by 2 and `n` by 2. -/
theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-2)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + (-1)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-1)) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.conditions rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.body rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.result rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = n - 2 := by linear_combination hq1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := a * I.sin (e + f * x)) (e := (n - 2) + 1) (r := P.pow (a * I.sin
      (e + f * x)) (n - 2) * (a * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + -1 * 1) (r := P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a * I.sin (e + f * x)) (e := (n - 2) + 1 + -1) (r := P.pow (a * I.sin
      (e + f * x)) (n - 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (b * I.fn .sec (e + f * x)) n * ((b * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n - 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : a * f * ((n - 2) + 1) ≠ 0 := by
    rw [show a * f * ((n - 2) + 1) = (n - 1) * a * f by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H2)) (H3)
  refine ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.sin (e + f * x)) (n - 2) * P.pow (b * I.fn .sec
      (e + f * x)) n * I.sin (e + f * x)) / I.fn .sec (e + f * x)) (L.fn.tan_eq_sin_mul_sec (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.sin (e + f * x)) (n - 2) * P.pow (b * I.fn .sec
      (e + f * x)) n) / I.fn .sec (e + f * x)) (L.fn.cos_eq_inv_sec (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub (P.pow (a * I.sin (e + f * x)) (n - 2) * P.pow (b * I.fn .sec
      (e + f * x)) n) (L.fn.sin_sq_eq_one_sub_inv_sec_sq (e + f * x)) ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H8)
  have hn3 : (n - 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.fn .sec (e + f * x) = X2 at *
  generalize P.pow (b * X2) n = X3 at *
  generalize P.pow (a * X1) (n - 2) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize I.tan (e + f * x) = X6 at *
  generalize eD1 : (n - 2) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_real : rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.HoldsForAllExponents .real := (rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_complex : rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi04_01_00_01Rule020SinPowerTimesSecPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule021SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule021SinPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real
