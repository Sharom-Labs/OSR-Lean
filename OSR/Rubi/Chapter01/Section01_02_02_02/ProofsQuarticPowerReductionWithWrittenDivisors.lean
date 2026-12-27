module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Quartic reduction with the written divisors -/

namespace OSR.Rubi

open OSR.Calculus

/-- The formula on a chart without the old selection tests. -/
def rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction with
    id := "integration.rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:3"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

end OSR.Rubi

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.conditions
      rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.body
        rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.result
      rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_real : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

private theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_off_all_cuts : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.HoldsOffAllCuts .complex :=
  rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_complex : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_off_all_cuts

end

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun _ => 1
    (∀ c ∈ rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c) ∧
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.varyingVariables env rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.body ∧
      ¬ (∀ c ∈ rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c) := by
  norm_num [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff] <;> try
      (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff] <;> try
      (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)

end OSR.Rubi

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The quartic recurrence requires its written divisor to be nonzero. -/
def rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests : CalculusRule :=
  { rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction with
    id := "integration.rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:5"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

private theorem rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.conditions
      rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.body
        rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.result
      rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests, rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg2 : d ≠ 0 := left_ne_zero_of_mul hba0
  have hg1 : d ^ 2 ≠ 0 := pow_ne_zero _ hg2
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_real : rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

private theorem rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_off_all_cuts : rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.HoldsOffAllCuts .complex :=
  rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_complex : rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_off_all_cuts

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionWithFewerSelectionTests, rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    ConditionHoldsWithPowers, intValue?_eq_some_iff, zpow_neg, zpow_one] <;> first
    | exact ⟨0, by norm_num⟩
    | (intro h; exact (h ⟨0, by norm_num⟩).elim)
    | (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)
    | skip


/-- The quartic recurrence requires its written divisor to be nonzero. -/
def rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests : CalculusRule :=
  { rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction with
    id := "integration.rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:11"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_real : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_real

theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_complex : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionWithFewerSelectionTests_holds_complex

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionWithFewerSelectionTests, rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    ConditionHoldsWithPowers, intValue?_eq_some_iff, zpow_neg, zpow_one] <;> exact ⟨1, by norm_num⟩


/-- The quartic recurrence requires its written divisor to be nonzero. -/
def rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests : CalculusRule :=
  { rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:24"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.conditions
      rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.body
        rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.result
      rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests, rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ h1 => ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw2 : m + 4 * p + 1 = w2 at *
  field_simp
  subst hw2 hz2
  grind

theorem rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests_holds_real : rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

private theorem rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests_holds_off_all_cuts : rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.HoldsOffAllCuts .complex :=
  rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests_holds_complex : rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests_holds_off_all_cuts

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun _ => 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionWithFewerSelectionTests, rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    ConditionHoldsWithPowers, intValue?_eq_some_iff, zpow_neg, zpow_one] <;> first
    | exact ⟨0, by norm_num⟩
    | (intro h; exact (h ⟨0, by norm_num⟩).elim)
    | (intro h; exact h.2 ⟨1, by norm_num [evalWithPowers]⟩)
    | skip


end

end OSR.Rubi
