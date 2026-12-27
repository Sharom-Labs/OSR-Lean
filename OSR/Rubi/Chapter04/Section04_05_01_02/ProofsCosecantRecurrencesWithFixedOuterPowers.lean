module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules010To013OfPowerOfLinearInCscByReduction
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc -- shake: keep (states a rule named directly below)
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
def rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .mul (.var "m") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.body
        rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.result
      rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hg1, hg2⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  rcases he1 with rfl | he1 <;> grind

theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule010CscTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .mul (.var "m") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.body
        rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.result
      rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hg2, hg1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  rcases he1 with rfl | he1 <;> grind

theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule011CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction with
  id := "integration.rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .mul (.var "m") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

section
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.conditions rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.body rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.result rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    mul_neg, one_mul, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, H1, H3, hn1⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  have hn3 : b * (m + 1) ≠ 0 := by
    rw [show b * (m + 1) = b * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H6, H6, H7⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), H6, H7⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc (e + f * x))) / ((m + 1) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H5)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * I.fn .csc (e + f * x) ) / (b * (m + 1) * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

/-- The written recurrence without exponent selection tests. -/
def rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate with
  id := "integration.rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

section
variable [CharZero 𝕜]

theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.conditions
      rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.body
        rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.result
      rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions, rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionNondegenerate, rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hg2⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by grind
    simp [ha, hb] at hbb0
  have hg3 := pow_ne_zero 2 hg1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_real : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_complex : rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule013CscCubedTimesPowerOfLinearInCscReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
