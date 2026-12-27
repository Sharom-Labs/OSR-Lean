module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules017To019WithPowersOfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules020To021OfPowerOfLinearInCscByReduction
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! Cosecant integration with polynomial weights, without the rule-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #17: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
        rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result
      rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn2, ho1n⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- #20: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.body
      rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.result rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors, rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20
  grind

theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #21: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate with
  id := "integration.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.conditions
      rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.body
      rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.result rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors, rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20
  grind

theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

/-- #22: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion with
  id := "integration.rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors.conditions rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors.body rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors.result rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors, rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A,
      env "B" = B, env "C" = C at *
  have H3 : b ≠ 0 := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H11, H9⟩, H11⟩, H11, H11, hp1.1⟩, ⟨H3, H3⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  field_simp
  ring

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- #23: keep only the conditions needed by the written expression. -/
def rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors : CalculusRule := { rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion with
  id := "integration.rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors.conditions rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors.body rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors.result rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors, rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A,
      env "C" = C at *
  have H3 : b ≠ 0 := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H9, H8⟩, H9⟩, H9, H9, hp1.1⟩, ⟨H3, H3⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  field_simp
  ring

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors_holds_real : rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors_holds_complex : rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
