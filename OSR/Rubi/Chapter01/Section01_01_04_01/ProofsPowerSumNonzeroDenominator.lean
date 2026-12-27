module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_04_01.StatedRules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # The power-sum recurrence without rule selection tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Only the written coefficient denominator is needed for this recurrence. -/
def rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator : CalculusRule :=
  { rubi01_01_04_01Rule004PowerOfXPowerSumReduction with
    id := "integration.rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "j") (.var "p")) (.int 1)) (.int 0)]
    description := "Power-sum reduction with a nonzero coefficient denominator" }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator.conditions
      rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator.body rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator.result
      rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator.integrals := by
  intro env hcs t hF
  simp [rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator, rubi01_01_04_01Rule004PowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x j + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬j * p + 1 = 0 := hcs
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
theorem rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator_holds_real :
    rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator.HoldsForAllExponents .real :=
  rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem power_sum_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "n" ∨ s = "x" then 2 else if s = "p" then 1/2 else 1
    let r := rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator, rubi01_01_04_01Rule004PowerOfXPowerSumReduction, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    RealPowerIsDefined, realWithHeads_pow, Real.rpow_two, Real.rpow_one]

/-- The recurrence has the same single denominator condition over ℂ. -/
theorem rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator_holds_complex :
    rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

private theorem power_sum_complex_instance :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "n" then 2 else if s = "x" then 2 + Complex.I else if s = "p" then 1/2 else 1
    let r := rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi01_01_04_01Rule004PowerOfXPowerSumReductionNonzeroDenominator, rubi01_01_04_01Rule004PowerOfXPowerSumReduction, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_two, pow_two, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_re]

end OSR.Rubi
