module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer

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

def rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion with
    id := "integration.rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:13"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.conditions
      rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.body
        rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.result
      rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e + f * t) (p + (-1)) = P.pow (e + f * t) p / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (e + f * t) (p + (-1)) = W1 at *
  generalize P.pow (e + f * t) p = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_real : rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws .real .real .real

theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun s => if s = "p" ∨ s = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_complex : rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_holds_of_laws .complex .complex .complex

theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun s => if s = "p" ∨ s = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionWithWrittenDivisors, rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]

end OSR.Rubi
