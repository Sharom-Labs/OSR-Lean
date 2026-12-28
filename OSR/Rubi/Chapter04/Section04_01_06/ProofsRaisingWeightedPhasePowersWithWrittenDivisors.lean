module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.FractionalPower.Functions

public import OSR.FractionalPower.Toolkit

import OSR.Toolkit.IntegerPowers

@[expose] public noncomputable section

/-! # Raising a phase power with a linear trigonometric weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Only the written scalar divisors and, where used, the equal-square balance. -/
def rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction with
    id := "integration.rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:41"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)] }

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg).add_const _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule047LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- Only the written scalar divisors and, where used, the equal-square balance. -/
def rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReduction with
    id := "integration.rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:42"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)] }

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hd1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule048LinearInSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- Only the written scalar divisors and, where used, the equal-square balance. -/
def rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReduction with
    id := "integration.rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:43"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)] }

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg).add_const _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v)) hd1.self_of_nhds
    ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _).fun_add ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule049LinearInCosTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
