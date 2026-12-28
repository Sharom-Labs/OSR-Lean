module

public import OSR.FractionalPower.PrincipalValues.Statement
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
def rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:66"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule066LinearPowerTimesLinearOverQuadraticReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:67"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule067LinearPowerTimesLinearOverQuadraticBinomialReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:72"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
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
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule072LinearPowerTimesLinearTimesQuadraticPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]


/-- The recurrence at every order for which its displayed divisors exist. -/
def rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:73"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.result rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_real :
    rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_complex :
    rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex

example :
    let env : String → ℝ := fun v => if v = "b" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionWithWrittenDivisors, rubi01_02_01_03Version4_16Rule073LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast, intValue?]

end OSR.Rubi
