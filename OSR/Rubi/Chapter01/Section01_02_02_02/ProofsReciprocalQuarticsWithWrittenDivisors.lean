module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Recurrences for a monomial divided by a quartic trinomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The exponent restriction only excludes the zero of the written divisor. -/
def rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction with
    id := "integration.rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:17"
    conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors.conditions rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors.body rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors.result rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors, rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨ha, hm⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d * x) (e := m + 2) (r := P.pow (d * x) m * (d * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)
  have hn2 : a * d * (m + 1) ≠ 0 := mul_ne_zero (mul_ne_zero ha hd) hm
  refine ⟨⟨hp3.1, H7⟩, ⟨⟨hp1.1, hn2⟩, mul_ne_zero ha (pow_ne_zero _ hd)⟩, ?_⟩
  generalize P.pow (d * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_real : rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- An input that has a value and fails the discarded exponent bound. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction.conditions := by
  norm_num [rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReductionWithWrittenDivisors, rubi01_02_02_02Rule026XPowerOverQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.one_rpow, Real.rpow_natCast]

/-- The exponent restriction only excludes the zero of the written divisor. -/
def rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction with
    id := "integration.rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:19"
    conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 3))) (.int 0)] }

private theorem rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors.conditions rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors.body rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors.result rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors, rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hC, hm⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + -1 * 3) (r := P.pow (d * x) m * ((d
      * x) ^ 3)⁻¹) 1 (-3) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + -1 * 3 + -1) (r := P.pow (d * x) m * ((d
      * x) ^ 4)⁻¹) 1 (-4) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + -1 * 4) (r := P.pow (d * x) m * ((d
      * x) ^ 4)⁻¹) 1 (-4) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨hp3.1, H7⟩, ⟨⟨hp1.1, mul_ne_zero hC hm⟩, hC⟩, ?_⟩
  have hn3 : x ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ H6)
  have hd : d ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)
  generalize P.pow (d * x) m = X1 at *
  generalize eD1 : m + -1 * 3 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_real : rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- An input that has a value and fails the discarded exponent bound. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction.conditions := by
  norm_num [rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReductionWithWrittenDivisors, rubi01_02_02_02Rule028XPowerOverQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.one_rpow, Real.rpow_natCast]

end OSR.Rubi
