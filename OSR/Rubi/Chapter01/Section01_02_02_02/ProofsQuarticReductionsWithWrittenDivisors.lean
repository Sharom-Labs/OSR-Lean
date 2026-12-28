module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Quartic reductions with written divisors -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction with
    id := "integration.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:7"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors.conditions
      OSR.Rubi.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors.body OSR.Rubi.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors.result
      OSR.Rubi.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors, OSR.Rubi.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : d ≠ 0 := left_ne_zero_of_mul hba0
  have hg2 : ¬m + 2 * p + 1 = 0 := by grind
  have hg3 : ¬(d) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (b * t ^ 2 + c * t ^ 4) p /
    (b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 4) = P.pow (d * t) m * (d * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 4) = W4 at *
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

theorem rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else if key = "m" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Rule007XPowerTimesQuarticPowerReductionWithWrittenDivisors, rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula without the original rule-selection tests. -/
def rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction with
    id := "integration.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:8"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors.conditions
      OSR.Rubi.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors.body OSR.Rubi.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors.result
      OSR.Rubi.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors, OSR.Rubi.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : d ≠ 0 := left_ne_zero_of_mul hba0
  have hg2 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (b * t ^ 2 + c * t ^ 4) p /
    (b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else if key = "m" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Rule008XPowerTimesQuarticPowerReductionWithWrittenDivisors, rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula without the original rule-selection tests. -/
def rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:19"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions
      OSR.Rubi.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body OSR.Rubi.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.result
      OSR.Rubi.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors, OSR.Rubi.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : d ≠ 0 := left_ne_zero_of_mul hba0
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else if key = "m" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
