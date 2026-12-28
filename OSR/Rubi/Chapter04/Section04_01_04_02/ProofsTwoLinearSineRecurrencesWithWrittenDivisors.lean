module

public import OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules020To021OfTwoPowersOfLinearInSinByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Recurrences with two powered linear sine factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the algebraic balance, when used, and the written divisors. -/
def rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):13"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)] }

theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.body
      rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by
    intro h
    have ha : a = 0 := by simpa [h] using he1
    exact hn4 (by simp [h, ha])
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : 2 * m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_off_all_cuts


theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" then 2 else if s = "a" || s = "b" || s = "f" || s = "A" || (s = "d" && false) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" then 2 else if s = "a" || s = "b" || s = "f" || s = "A" || (s = "d" && false) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

/-- Keep the algebraic balance, when used, and the written divisors. -/
def rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):14"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)] }

theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body
      rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by
    intro h
    have ha : a = 0 := by simpa [h] using he1
    exact hn4 (by simp [h, ha])
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : 2 * m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_off_all_cuts


theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" then 2 else if s = "a" || s = "b" || s = "f" || s = "A" || (s = "d" && false) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" then 2 else if s = "a" || s = "b" || s = "f" || s = "A" || (s = "d" && false) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

/-- Keep the algebraic balance, when used, and the written divisors. -/
def rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):19"
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)] }

theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.body
      rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_off_all_cuts


theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" then 2 else if s = "a" || s = "b" || s = "f" || s = "A" || (s = "d" && true) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" then 2 else if s = "a" || s = "b" || s = "f" || s = "A" || (s = "d" && true) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

/-- Keep the algebraic balance, when used, and the written divisors. -/
def rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):20"
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)] }

theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body
      rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_off_all_cuts


theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "c" then 2 else if s = "a" || s = "b" || s = "f" || s = "A" || (s = "d" && true) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two]

theorem rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "c" then 2 else if s = "a" || s = "b" || s = "f" || s = "A" || (s = "d" && true) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two]

end OSR.Rubi
