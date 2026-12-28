module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Affine recurrences with only their written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction with
    id := "integration.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:14"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)] }

theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions
      rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body
        rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.result
      rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hb, hd⟩, hp⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e + f * t) (p + (-1)) = P.pow (e + f * t) p / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e + f * t) (p + (-2)) = P.pow (e + f * t) p / (e + f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (e + f * t) (p + (-1)) = W1 at *
  generalize P.pow (e + f * t) (p + (-2)) = W2 at *
  generalize P.pow (e + f * t) p = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : p + -1 = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_real : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_of_laws .real .real .real

theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_complex : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_of_laws .complex .complex .complex

theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

def rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction with
    id := "integration.rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:15"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)] }

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions
      rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body
        rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.result
      rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hp, hr⟩, hs⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (e + f * t) (p + 1) = W1 at *
  generalize P.pow (e + f * t) p = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * e + -(a * f) = w1 at *
  generalize hw2 : d * e + -(c * f) = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_real : rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_of_laws .real .real .real

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_complex : rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_of_laws .complex .complex .complex

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

def rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:13"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_real : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_real

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_complex : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_complex

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

def rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:14"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_real : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_real

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_complex : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionWithWrittenDivisors_holds_complex

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

def rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction with
    id := "integration.rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:19"
    conditions := [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "f")))) (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body
        rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.result rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨H2, H6, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination -h)
  have hn3 : d ^ 2 * (d * e + -1 * c * f) * (n + 1) ≠ 0 := by
    rw [show d ^ 2 * (d * e + -1 * c * f) * (n + 1) = (-1) * (n + 1) * d ^ 2 * (c * f - d
        * e) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : d * e + -1 * c * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : d * e + -1 * c * f = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_real : rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun s => if s = "p" ∨ s = "n" ∨ s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionWithWrittenDivisors, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

end OSR.Rubi
