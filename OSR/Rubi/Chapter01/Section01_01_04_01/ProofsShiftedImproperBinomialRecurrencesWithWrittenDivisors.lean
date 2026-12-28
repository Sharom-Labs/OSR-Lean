module

public import OSR.Rubi.Chapter01.Section01_01_04_01.ProofsRules002To015OfPowerOfXPowerSumByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Improper binomial recurrences at their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the written divisors, not the recurrence selectors. -/
def rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_01Rule003PowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:3"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "j") (.var "p")) (.int 1)) (.int 0),
      .ne (.var "a") (.int 0)] }

private theorem rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors.conditions rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors.result rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_01Rule003PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H4, H5⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := j + -1 * 1) (r := P.pow x j * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := j + -1 * 1 + -1) (r := P.pow x j * (x ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * j) (r := P.pow x n * (P.pow x j)⁻¹) 1 (-1) 0 H10 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  refine ⟨⟨hp5.1, ⟨H9, H10⟩, H11⟩, ⟨⟨⟨⟨H9, H10⟩, hp6.1⟩, hp1.1,
      mul_ne_zero (mul_ne_zero (H5) (H4)) (mul_ne_zero ((L.pow_ne H9)) (inv_ne_zero
          ((L.pow.ne_zero _ _ H9))))⟩, mul_ne_zero (H5) (H4)⟩, ?_⟩
  have hx1 : P.pow x j ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : j * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule003PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Keep the written divisors, not the recurrence selectors. -/
def rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_01Rule005PowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:5"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors.conditions
      rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors.result
      rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_01Rule005PowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 : n * p + 1 ≠ 0 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x j + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a * P.pow v j + b * P.pow v n) hbc.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_add ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = P.pow
    (a * P.pow t j + b * P.pow t n) p / (a * P.pow t j + b * P.pow t n) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = W1 at *
  generalize P.pow (a * P.pow t j + b * P.pow t n) p = W2 at *
  generalize P.pow t j = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz3 : a * W3 + b * W4 = z3 at *
  generalize hw1 : n * p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_01Rule005PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Keep the written divisors and order balance, not the recurrence selectors. -/
def rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_04_01Rule008PowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:8"
    conditions := [.ne (.var "n") (.var "j"),
      .eq (.app2 .add (.app2 .mul (.var "j") (.var "p")) (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors.conditions
      rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors.body rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors.result
      rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors, rubi01_01_04_01Rule008PowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x j + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p = 0 := by grind
  have hg2 : ¬n + -j = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a * P.pow v j + b * P.pow v n) hbc.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_add ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = P.pow
    (a * P.pow t j + b * P.pow t n) p / (a * P.pow t j + b * P.pow t n) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a * P.pow t j + b * P.pow t n) (p + (-1)) = W1 at *
  generalize P.pow (a * P.pow t j + b * P.pow t n) p = W2 at *
  generalize P.pow t j = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz3 : a * W3 + b * W4 = z3 at *
  generalize hw1 : n + -j = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors_holds_real : rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_01Rule008PowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
