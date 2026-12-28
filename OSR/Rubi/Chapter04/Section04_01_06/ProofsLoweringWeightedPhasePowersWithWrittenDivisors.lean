module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.FractionalPower.Functions

public import OSR.FractionalPower.Toolkit

import OSR.Toolkit.IntegerPowers

@[expose] public noncomputable section

/-! # Lowering a phase power with a linear sine or cosine weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Only the written scalar divisors and, where used, the equal-square balance. -/
def rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReduction with
    id := "integration.rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:32"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).add_const _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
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

theorem rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "n" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "n" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule038LinearInSinTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

/-- Only the written scalar divisors and, where used, the equal-square balance. -/
def rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReduction with
    id := "integration.rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:33"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

set_option maxHeartbeats 1000000 in
theorem rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.conditions
      rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.body rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.result
      rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x))
    (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hb1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n /
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + (-1)) = W1 at *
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

theorem rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "n" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_holds_of_laws
      FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "x" ∨ s = "d" ∨ s = "c" then 0 else if s = "n" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReductionWithWrittenDivisors, rubi04_01_06Rule039LinearInCosTimesPowerOfLinearInCosAndSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
