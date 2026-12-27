module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Two affine powers over a squared affine factor -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The formula without the original selection tests. -/
def rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion with
    id := "integration.rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:61"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .ne (.var "f") (.int 0)] }

/-- The formula without the original selection tests. -/
def rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion with
    id := "integration.rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:53"
    conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0),
    .ne (.var "f") (.int 0)] }

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.conditions
      rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.body
        rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.result
      rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : (e + f * t) ^ 2 = z3 at *
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_real : rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_off_all_cuts : rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_complex : rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_off_all_cuts

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.conditions
      rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.body
        rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.result
      rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : (e + f * t) ^ 2 = z3 at *
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_real : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_off_all_cuts : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_complex : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors_holds_off_all_cuts

end

open OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "m" ∨ key = "n" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion.conditions := by
  norm_num [rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "m" ∨ key = "n" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion.conditions := by
  norm_num [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansionWithWrittenDivisors, rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
