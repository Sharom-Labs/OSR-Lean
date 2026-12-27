module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_01.StatedRules001To015
public import OSR.Toolkit.BinomialRuleCopies
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology

end

section
open Calculus

def rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction : CalculusRule := { rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy with
  conditions := [(.gt (Toolkit.variableExpression "j") (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.sumExpression (Toolkit.variableExpression "n") (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.integerExpression 1))))), (.gt (Toolkit.variableExpression "n") (Toolkit.variableExpression "j")),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    assignmentWithIntegralValues, Real.sin_pi_div_two, Real.sqrt_pos])

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.4.1 #4: lowering `p` by 1. -/
theorem rubi01_01_04_01Rule004PowerOfXPowerSumReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule004PowerOfXPowerSumReduction.conditions
      rubi01_01_04_01Rule004PowerOfXPowerSumReduction.body rubi01_01_04_01Rule004PowerOfXPowerSumReduction.result
      rubi01_01_04_01Rule004PowerOfXPowerSumReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_04_01Rule004PowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, ho2, ho3, ho4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho4n := oc.ne _ _ ho4
  have ho41n := oc.ne _ _ (oc.trans _ _ _ ho4 ho1)
  have ho43n := oc.ne _ _ (oc.trans _ _ _ ho4 ho3)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x j + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬j * p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a * P.pow v j + b * P.pow v n) hbc.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_add ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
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
  generalize hw1 : j * p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

omit [CharZero 𝕜] in
/-- 1.1.4.1 #5: lowering `p` by 1. -/
theorem rubi01_01_04_01Rule005PowerOfXPowerSumReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule005PowerOfXPowerSumReduction.conditions
      rubi01_01_04_01Rule005PowerOfXPowerSumReduction.body rubi01_01_04_01Rule005PowerOfXPowerSumReduction.result
      rubi01_01_04_01Rule005PowerOfXPowerSumReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_04_01Rule005PowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, ho2, ho3, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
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

theorem rubi01_01_04_01Rule005PowerOfXPowerSumReduction_holds_real : rubi01_01_04_01Rule005PowerOfXPowerSumReduction.HoldsForAllExponents .real :=
  rubi01_01_04_01Rule005PowerOfXPowerSumReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_04_01Rule005PowerOfXPowerSumReduction_holds_complex : rubi01_01_04_01Rule005PowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_01Rule005PowerOfXPowerSumReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

/-- 1.1.4.1 #8: lowering `p` by 1. -/
theorem rubi01_01_04_01Rule008PowerOfXPowerSumReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule008PowerOfXPowerSumReduction.conditions
      rubi01_01_04_01Rule008PowerOfXPowerSumReduction.body rubi01_01_04_01Rule008PowerOfXPowerSumReduction.result
      rubi01_01_04_01Rule008PowerOfXPowerSumReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_04_01Rule008PowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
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

theorem rubi01_01_04_01Rule008PowerOfXPowerSumReduction_holds_real : rubi01_01_04_01Rule008PowerOfXPowerSumReduction.HoldsForAllExponents .real :=
  rubi01_01_04_01Rule008PowerOfXPowerSumReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_04_01Rule008PowerOfXPowerSumReduction_holds_complex : rubi01_01_04_01Rule008PowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_01Rule008PowerOfXPowerSumReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_04_01Rule015PowerOfPowerSumInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_04_01Rule015PowerOfPowerSumInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_04_01Rule015PowerOfPowerSumInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_04_01Rule015PowerOfPowerSumInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_04_01Rule002PowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule002PowerOfXPowerSumReduction.conditions rubi01_01_04_01Rule002PowerOfXPowerSumReduction.body rubi01_01_04_01Rule002PowerOfXPowerSumReduction.result rubi01_01_04_01Rule002PowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule002PowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule002PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Ho1, H1, ⟨H2, k1, hi1⟩, ⟨H3, Ho2⟩, Ho3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := j + -1 * 1) (r := P.pow x j * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := j + -1 * 1 + -1) (r := P.pow x j * (x ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : j - n ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho3 Ho3
      (by push_cast; linear_combination -h)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) = ((-1) * (j - n) * P.pow x j * a
        * (p + 1)) / (x) by (generalize P.pow x j = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        ((L.pow_ne H8))) (H4)) (hn2)) ((L.pow.ne_zero _ _ H8))
  have hn4 : a * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) = (-1) * (j - n) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (hn2)
  refine ⟨⟨⟨⟨H8, H9⟩, hp5.1⟩, H8, (L.pow_ne H8)⟩, ⟨⟨⟨⟨H8, H9⟩, hp5.1⟩, hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H8)
  have hn5 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_01Rule002PowerOfXPowerSumReduction_holds_real : rubi01_01_04_01Rule002PowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_01Rule002PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_01Rule002PowerOfXPowerSumReduction_holds_complex : rubi01_01_04_01Rule002PowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule002PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_04_01Rule003PowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule003PowerOfXPowerSumReduction.conditions rubi01_01_04_01Rule003PowerOfXPowerSumReduction.body rubi01_01_04_01Rule003PowerOfXPowerSumReduction.result rubi01_01_04_01Rule003PowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule003PowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule003PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Ho1, H1, ⟨H2, k1, hi1⟩, ⟨H3, Ho2⟩, H4, H5, H6, H7, H8⟩ := hc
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

theorem rubi01_01_04_01Rule003PowerOfXPowerSumReduction_holds_real : rubi01_01_04_01Rule003PowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_01Rule003PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_04_01Rule003PowerOfXPowerSumReduction_holds_complex : rubi01_01_04_01Rule003PowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule003PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_04_01Rule006PowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule006PowerOfXPowerSumReduction.conditions rubi01_01_04_01Rule006PowerOfXPowerSumReduction.body rubi01_01_04_01Rule006PowerOfXPowerSumReduction.result rubi01_01_04_01Rule006PowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule006PowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule006PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Ho1, Hg1, Ho2, Ho3, Ho4, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : j - n ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho3 Ho3
      (by push_cast; linear_combination -h)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : b * (n + -1 * j) * (p + 1) * (P.pow x n * x⁻¹) ≠ 0 := by
    rw [show b * (n + -1 * j) * (p + 1) * (P.pow x n * x⁻¹) = ((-1) * (j - n) * P.pow x n * b
        * (p + 1)) / (x) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        ((L.pow_ne H6))) (H3)) (hn2)) ((L.pow.ne_zero _ _ H5))
  have hn4 : b * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show b * (n + -1 * j) * (p + 1) = (-1) * (j - n) * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, H6, (L.pow_ne H6)⟩, ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hn5 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_01Rule006PowerOfXPowerSumReduction_holds_real : rubi01_01_04_01Rule006PowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_01Rule006PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_01Rule006PowerOfXPowerSumReduction_holds_complex : rubi01_01_04_01Rule006PowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule006PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_04_01Rule007PowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule007PowerOfXPowerSumReduction.conditions rubi01_01_04_01Rule007PowerOfXPowerSumReduction.body rubi01_01_04_01Rule007PowerOfXPowerSumReduction.result rubi01_01_04_01Rule007PowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule007PowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule007PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Ho1, Hg1, Ho2, Ho3, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := j + -1 * 1) (r := P.pow x j * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := j + -1 * 1 + -1) (r := P.pow x j * (x ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a
      * P.pow x j + b * P.pow x n) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : j - n ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho3 Ho3
      (by push_cast; linear_combination -h)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) = ((-1) * (j - n) * P.pow x j * a
        * (p + 1)) / (x) by (generalize P.pow x j = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        ((L.pow_ne H5))) (H1)) (hn2)) ((L.pow.ne_zero _ _ H5))
  have hn4 : a * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) = (-1) * (j - n) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H1)) (hn2)
  refine ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, H5, (L.pow_ne H5)⟩, ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H5)
  have hn5 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_01Rule007PowerOfXPowerSumReduction_holds_real : rubi01_01_04_01Rule007PowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_01Rule007PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_04_01Rule007PowerOfXPowerSumReduction_holds_complex : rubi01_01_04_01Rule007PowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule007PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K} {P : PowerExtension I}

local notation "rule11" => rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction

/-- The two ordering guards imply `n < 2` in the ordered real coordinates, so the
coefficient denominator is nonzero without a new guard. -/
private theorem sqrt_power_sum_reduction [CharZero K] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" (rule11).conditions (rule11).body (rule11).result (rule11).integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction,
    rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy,
    Toolkit.variableExpression, Toolkit.integerExpression, Toolkit.sumExpression, Toolkit.productExpression, assignmentWithIntegrals] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [IsDifferentiableTerm, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    and_true, true_and, neg_one_mul] at hc hF ⊢
  read_rule
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n at hc hF ⊢
  obtain ⟨hl, hu, _, _, hb, _⟩ := hc
  obtain ⟨⟨⟨hj, hn⟩, hR⟩, hS⟩ := hF
  have hD : n + -2 ≠ 0 := by
    intro h
    exact O.combination _ _ _ _ 1 1 0 (by decide) hl hu (by push_cast; linear_combination -h)
  have hx := L.pow.ne_zero _ _ hn
  have hJn := L.pow_ne hj
  have hNn := L.pow_ne hn
  have hC := mul_ne_zero hb hD
  have sq := L.root_sq _ hR
  have hj1 := L.shift (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) hj rfl
    (by push_cast; ring) (by simp)
  have hn1 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) hn rfl
    (by push_cast; ring) (by simp)
  have hn2 := L.shift (e := n + -1 + -1) (r := P.pow x n * (x⁻¹) ^ 2) 1 (-2) hn rfl
    (by push_cast; ring) (by simp [zpow_neg, inv_pow])
  have hnj := L.pow_eq_of_two_exponent_integer_shift (e := n + -j) (r := P.pow x n * (P.pow x j)⁻¹) 1 (-1) 0 hn hj rfl
    (by push_cast; ring) (by simp)
  simp only [hj1.2, hn1.2, hn2.2, hnj.2]
  have hnJ := mul_ne_zero hNn (inv_ne_zero hJn)
  have hnX := mul_ne_zero hNn (inv_ne_zero hx)
  refine ⟨⟨⟨hnj.1, ⟨hj, hn⟩, hR⟩, mul_ne_zero hnJ hS⟩,
    ⟨⟨⟨⟨⟨hj, hn⟩, hR⟩, hn1.1, mul_ne_zero hC hnX⟩, hC⟩, ?_⟩, ?_⟩
  · intro _
    exact L.ne_zero_of_root_ne_zero hR hS
  · generalize I.root (a * P.pow x j + b * P.pow x n) 2 = S at hS sq ⊢
    rw [← sq]
    generalize P.pow x j = J at hJn sq ⊢
    generalize P.pow x n = N at hNn sq ⊢
    field_simp [hS, hJn, hNn, hx, hb, hD]
    rw [sq]
    ring

/-- Instance: `a=b=n=1`, `j=1/2`, `x=1`. -/
theorem rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction_holds_real : (rule11).HoldsForAllExponents .real :=
  sqrt_power_sum_reduction InterpretationLaws.real NatCombinationOfPositiveDifferencesNonzeroLaw.real

/-- Instance: `a=b=n=1`, `j=1/2`, `x=1`. -/
theorem rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction_holds_complex : (rule11).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  sqrt_power_sum_reduction InterpretationLaws.complex NatCombinationOfPositiveDifferencesNonzeroLaw.complex

end

end OSR.Rubi
