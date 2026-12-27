module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules032To034OfCscPowerAndLinearInCscByReduction
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Cosecant recurrences without exponent selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions.body
        rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions.result
      rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionNondegenerate, rubi04_05_01_02Rule032CscPowerOverLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn UnaryOperation.csc (e + f * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by grind
    simp [ha, hb] at hbd0
  have hb : b ≠ 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f = 0 ∧ ¬a + b * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (f * (a + b * I.fn UnaryOperation.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn UnaryOperation.csc (e + f * t)) (n + (-2)) = P.pow (d * I.fn UnaryOperation.csc (e + f * t))
    n / (d * I.fn UnaryOperation.csc (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule032CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions"
  conditions := [.or (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.eq (.var "b") (.int 0)),
    .or (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.eq (.app2 .add (.var "n") (.int 1)) (.int 0)),
    .ne (.var "f") (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions.body
        rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions.result
      rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionNondegenerate, rubi04_05_01_02Rule033CscPowerOverLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hleft, hright, hn1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg2 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by rcases hleft with h | h <;> grind
    simp [ha, hb] at hbd0
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f = 0 ∧ ¬a + b * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (f * (a + b * I.fn UnaryOperation.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    exact Or.inl (by grind)
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero _ hg2
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  have he1 : a ^ 2 + -b ^ 2 = 0 ∨ b = 0 ∧ n + 1 = 0 := by tauto
  field_simp
  subst hz4
  rcases he1 with he1 | ⟨hb, hn⟩
  · grind
  · subst b
    grind

theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule033CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction with
  id := "integration.rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.int 0)] }

section
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions.conditions rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions.body rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, mul_neg, mul_one, one_mul, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H3, H5, hn4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 3) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 3)⁻¹) 1 (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 3 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 4)⁻¹) 1 (-4) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : n - 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn2 : b * f * (n + -1 * 2) ≠ 0 := by
    rw [show b * f * (n + -1 * 2) = (n - 2) * b * f by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H5)) (H3)
  have hn3 : b * (n + -1 * 2) ≠ 0 := by
    rw [show b * (n + -1 * 2) = (n - 2) * b by ring]
    exact mul_ne_zero (hn1) (H5)
  refine ⟨⟨⟨⟨H8, hp1.1⟩, H8, H8⟩, H8, H9⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, hp1.1⟩,
      hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n) / (b * I.fn .csc (e + f * x) ^ 3))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hd : d ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H7)).1
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : n + -1 * 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule066CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction with
  id := "integration.rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)] }

section
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions.conditions rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions.body rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H4, H3, hn1⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have H2 : d ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H7)).1
  have hn2 := mul_ne_zero (mul_ne_zero H4 H3) hn1
  have hn3 := mul_ne_zero (mul_ne_zero H4 H2) hn1
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H8, H9⟩, H8, H8⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, H7⟩, hn2⟩,
      hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) n * (n + 1))) /
      (a * n)) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hd : d ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H7)).1
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule068CscPowerOverLinearInCscReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
