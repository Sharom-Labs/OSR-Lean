module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules043To045OfLinearPowerAndLinearByReduction
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Quadratic recurrences with their written denominators -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:42"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + (-1)) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else if v = "m" then -5 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:43"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .ne (.var "a") (.int 0),
      .ne
      (.var "c") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn2, hn3, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else if v = "m" then -5 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?, rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction]

-- The original and its Nondegenerate copy write the same recurrence.
example :
    rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.body = rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body ∧
    rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.result = rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result ∧
    rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals = rubi01_02_01_03Version4_16Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by decide


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:58"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + (-1)) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:60"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule060LinearPowerTimesLinearTimesQuadraticPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]

end OSR.Rubi
