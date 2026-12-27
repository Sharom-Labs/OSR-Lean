module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRule003SinPowerTimesQuadraticBinomialInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRule010PowerOfLinearInSinTimesQuadraticInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRule011PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- A quadratic-weight recurrence restricted only by its identity, divisors and nonzero primitive coefficient. -/
def rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "A") (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body
      rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionNondegenerate, rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hn1 : b ≠ 0 := by grind
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hg1 hb10
  grind

theorem rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

/-- A quadratic-weight recurrence restricted only by its identity, divisors and nonzero primitive coefficient. -/
def rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "B")))) (.app2 .mul (.var "b") (.var "C"))) (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

private theorem rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.body
      rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.result rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionNondegenerate, rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, he1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hn1 : a ≠ 0 := by grind
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

/-- A quadratic-weight recurrence restricted only by its identity, divisors and nonzero primitive coefficient. -/
def rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.var "A") (.var "C")) (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

private theorem rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body
      rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, he1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hn1 : a ≠ 0 := by grind
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

end OSR.Rubi
