module

public import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules023To029WithPowersOfLinear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Two affine powers with arbitrary orders

The recurrences shift powers by integers. Their validity depends on the
written divisors and, for the paired factors, the given coefficient balance.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence with just its written divisors. -/
def rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_02Rule006TwoLinearPowersReduction with
  id := "integration.rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:5"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

private theorem rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.conditions
      rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.body rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.result
      rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule006TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "b" ∨ k = "d" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule006TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update]

theorem rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "b" ∨ k = "d" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_02Rule006TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule006TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

/-- The recurrence with just its written divisors. -/
def rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_02Rule008TwoLinearPowersReduction with
  id := "integration.rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:7"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.conditions rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.body rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.result rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule008TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d at *
  obtain ⟨hbal, ha, hc, hm⟩ := hc
  obtain ⟨hA, hC⟩ := hF
  have hA0 := L.pow.ne_zero _ _ hA
  have hC0 := L.pow.ne_zero _ _ hC
  have hA1 := L.shift (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 hA rfl
    (by push_cast; ring) (by simp)
  have hC1 := L.shift (e := m + 1) (r := P.pow (c + d * x) m * (c + d * x)) 1 1 hC rfl
    (by push_cast; ring) (by simp)
  have hA2 := L.shift (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 hA rfl
    (by push_cast; ring) (by simp)
  have hC2 := L.shift (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 hC rfl
    (by push_cast; ring) (by simp)
  have hD : 2 * a * c * (m + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hc) hm
  refine ⟨⟨hA1.1, hC1.1⟩, ⟨⟨⟨hA1.1, hC1.1⟩, hD⟩, hD⟩, ?_⟩
  simp only [hA1.2, hC1.2, hA2.2, hC2.2]
  generalize P.pow (a + b * x) m = U, P.pow (c + d * x) m = V at *
  field_simp
  linear_combination (m + 1) * x * U * V * hbal

theorem rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "b" ∨ k = "d" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule008TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update]

theorem rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "b" ∨ k = "d" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_02Rule008TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule008TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

/-- The recurrence with just its written divisors. -/
def rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate with
  id := "integration.rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:23"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)] }

private theorem rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.conditions rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.body
        rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.result rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule023TwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hn5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b
      * x) (m) * (a + b * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b
      * x) (m)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => H6 (by linear_combination -h)
  have hn3 := mul_ne_zero hn4 hn5
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (m) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "b" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule023TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update]

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "b" then 0 else if k = "m" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_02Rule023TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule023TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

/-- The recurrence with just its written divisors. -/
def rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_02Rule027TwoLinearPowersReduction with
  id := "integration.rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:18"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

private theorem rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.conditions rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.body rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.result rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule027TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hbal, hb, hm⟩ := hc
  obtain ⟨hA, hC⟩ := hF
  have hC0 := L.pow.ne_zero _ _ hC
  have hA1 := L.shift (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 hA rfl
    (by push_cast; ring) (by simp)
  have hA2 := L.shift (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 hA rfl
    (by push_cast; ring) (by simp)
  have hC1 := L.shift (e := n + -1) (r := P.pow (c + d * x) n * (c + d * x)⁻¹) 1 (-1) hC rfl
    (by push_cast; ring) (by simp)
  have hC2 := L.shift (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d * x)⁻¹) 1 (-1) hC rfl
    (by push_cast; ring) (by simp)
  refine ⟨⟨hA, hC2.1⟩, ⟨⟨⟨hA1.1, hC⟩, mul_ne_zero hb hm⟩, hm⟩, ?_⟩
  simp only [hA1.2, hA2.2, hC1.2, hC2.2]
  generalize P.pow (a + b * x) m = U, P.pow (c + d * x) n = V at *
  generalize hW : c + d * x = W at *
  generalize hM : m + n + 1 = M at *
  field_simp
  subst hW hM
  linear_combination n * U * V * hbal

theorem rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "m" ∨ k = "n" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule027TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update]

theorem rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "m" ∨ k = "n" then 1/3 else 1
    (∀ c ∈ rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_02Rule027TwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_02Rule027TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

end OSR.Rubi
