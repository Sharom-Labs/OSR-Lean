module

public import OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Recurrences with one powered and one unpowered linear sine factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Only the denominator of the written recurrence needs to be nonzero. -/
def rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate with
  id := "integration.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):3"
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)] }

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.conditions
      rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.body
      rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.result rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_real : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_off_all_cuts : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_off_all_cuts


theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" || s = "c" then 2 else if s = "b" || s = "d" || s = "f" || s = "A" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" || s = "c" then 2 else if s = "b" || s = "d" || s = "f" || s = "A" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

/-- Only the denominator of the written recurrence needs to be nonzero. -/
def rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):4"
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)] }

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body
      rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_off_all_cuts


theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" || s = "c" then 2 else if s = "b" || s = "d" || s = "f" || s = "A" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" || s = "c" then 2 else if s = "b" || s = "d" || s = "f" || s = "A" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

end OSR.Rubi
