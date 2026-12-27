module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.4.1 #24: lowering `m` by 2. -/
theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.conditions
      rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.body rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.result
      rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (e + f * t)) (m + (-2)) = P.pow (b * I.cos (e + f * t)) m /
    (b * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.sec_eq] at *
  generalize P.pow (b * I.cos (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.cos (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_real : rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_complex : rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

omit [CharZero 𝕜] in
/-- 4.5.4.1 #25: lowering `m` by 2. -/
theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.conditions
      rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.body rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.result
      rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csc_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (m + (-2)) = P.pow (b * I.sin (e + f * t)) m /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (b * I.sin (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_real : rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_complex : rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.conditions rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.body rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.result rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, -, H2, H3, H4, H5, H6, H7⟩ := hc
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

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_real : rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.HoldsForAllExponents .real := rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_complex : rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule022PowerOfLinearInCscTimesQuadraticInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.conditions rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.body rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.result rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, -, H2, H3, H4, H5, H6⟩ := hc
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

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_real : rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.HoldsForAllExponents .real := rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_complex : rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule023PowerOfLinearInCscTimesQuadraticBinomialInCscExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
