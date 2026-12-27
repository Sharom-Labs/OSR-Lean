module
public import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsUnreleasedRules024To027AndVersion4_16Rules009To015
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Release quartic reductions with written divisors -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula without the original rule-selection tests. -/
def rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:9"
    conditions := [.ne (.var "c") (.int 0),
    .ne
      (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0),
    .ne
      (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1))
      (.int 1))) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body
        rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.result
      rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionNondegenerate] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 1 = w2 at *
  generalize hw3 : m + 4 * p + -1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else if key = "m" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Version4_16Rule009XPowerTimesQuarticTrinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula without the original rule-selection tests. -/
def rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:10"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions
      OSR.Rubi.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body OSR.Rubi.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.result
      OSR.Rubi.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors, OSR.Rubi.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReduction] at hcs hF ⊢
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

theorem rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else if key = "m" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_02Version4_16Rule010XPowerTimesQuarticTrinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- The formula without the original rule-selection tests. -/
def rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:11"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private theorem rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions
      OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.result
      OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors, OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn2 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : d ≠ 0 := left_ne_zero_of_mul hba0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_off_all_cuts : OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_off_all_cuts

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else if key = "m" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
