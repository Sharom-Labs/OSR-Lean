module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.3.1 #38: lowering `n` by 2. -/
theorem rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions
      rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body
        rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.result
      rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨hn4, hn5, hn3⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := fc.csc_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-2)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + n = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real : rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .real
  :=
  rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_complex : rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule038PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.result rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, Ho1, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * f * (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show a * f * (m + 1) * (a ^ 2 + -1 * b ^ 2) = (m + 1) * a * f * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H5)) (hn2)) (hn3)
  have hn5 : a * (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show a * (m + 1) * (a ^ 2 + -1 * b ^ 2) = (m + 1) * a * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (hn2)) (hn3)
  refine ⟨⟨⟨⟨H14, hp1.1⟩, H14, H13⟩, H14, H14⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H10)), H14,
      hp1.1⟩, H14, H13⟩, hn4⟩, hn5⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H10)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * b * (-(A * b) + B * a) * (a * n + a + b * I.fn .csc
      (e + f * x) * m + b * I.fn .csc (e + f * x) * n + 2 * b * I.fn .csc (e + f * x))) / (a *
      (m + 1) * (a - b) * (a + b))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H10)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H10)
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a ^ 2 + -1 * b ^ 2 = D2 at *
  generalize eD3 : a - b = D3 at *
  generalize eD4 : a + b = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real : rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_complex : rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule035PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.result rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, Hg1, Ho1, Hg2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1 (-2) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + n ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Hg1 Hg2
      (by push_cast; linear_combination h)
  have hn2 : f * (m + n) ≠ 0 := by
    rw [show f * (m + n) = f * (m + n) by ring]
    exact mul_ne_zero (H5) (hn1)
  have hn3 : m + n ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H14, hp4.1⟩, H14, hp1.1⟩, H14, H14⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H10)), H14,
      H11⟩, H14, hp1.1⟩, hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H10)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * B * (a * n + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n)) / (I.fn .csc (e + f * x) * (m + n) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H10)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H10)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real : rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_complex : rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule036PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.result rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, Hg1, Ho1, Ho2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))) 1 1 H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n ≠ 0 := fun h0 => Ho2.elim (fun Ho2' => O.combination _ _ _ _ 1 0 1
      (by decide) Ho2' Ho2' (by push_cast; linear_combination (-1) * h0)) (fun Ho2' =>
      (by norm_num : (-1 : 𝕜) ≠ 0) (by linear_combination h0 - (-1) * Ho2'))
  have hn2 : f * n ≠ 0 := by
    rw [show f * n = f * n by ring]
    exact mul_ne_zero (H5) (hn1)
  have hn3 : d * n ≠ 0 := by
    rw [show d * n = d * n by ring]
    exact mul_ne_zero (H7) (hn1)
  refine ⟨⟨⟨⟨H14, hp3.1⟩, H14, hp4.1⟩, H14, H14⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H10)), H14,
      H11⟩, H14, H13⟩, hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H10)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H14 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(A * P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * (a * n + a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n + b * I.fn .csc (e + f * x)))) / (n * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H10)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H10)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real : rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_complex : rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_03_01Rule037PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
