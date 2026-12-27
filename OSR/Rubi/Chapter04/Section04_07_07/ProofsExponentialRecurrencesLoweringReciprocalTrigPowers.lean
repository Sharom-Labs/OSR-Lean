module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Exponential–trigonometric recurrences on the written domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the written divisors and logarithm domain, without selecting a range of orders. -/
def rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_07_07Rule017ExpTimesSecPowerReduction with
  id := "integration.rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:17"
  conditions := [.defined (.app1 .ln (.var "F")), .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 1), .ne (.var "n") (.int 2)] }

private theorem rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors_holds_of_laws
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.body rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.result rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hc t hF
  simp [rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors, rubi04_07_07Rule017ExpTimesSecPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    L.pow.pow_two, L.pow.pow_neg_one] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
    env "n" = n at *
  obtain ⟨hlog, he, h1, h2⟩ := hc
  obtain ⟨hExp, hPhase, hPow⟩ := hF
  have hn1 : n + -(1 : 𝕜) ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.2 h1
  have hn2 : n + -(2 : 𝕜) ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.2 h2
  have hA1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (d + e * x)) (n + -(1 : 𝕜)) :=
    hPow.mono fun x h => L.pow.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hA2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (d + e * x)) (n + -(2 : 𝕜)) :=
    hPow.mono fun x h => L.pow.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hD1 := mul_ne_zero he hn1
  have hD2 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he) hn1) hn2
  have hB := (L.alg.const_base F (c * (a + b * t)) hlog).comp t
    ((hasDerivAt_const_add_const_mul_id a b t).const_mul c)
  have hP := hasDerivAt_const_add_const_mul_id d e t
  have hQ := (Toolkit.hasDerivAt_fieldInterpretation_sec L.fn (L.fn.sec_ne _ hPhase.self_of_nhds)).comp t hP
  have hG := (L.fn.sin (d + e * t)).comp t hP
  have hW1 := L.pow.hasDerivAt_comp_div (f := fun v => I.fn .sec (d + e * v)) hA1.self_of_nhds hQ
  have hW2 := L.pow.hasDerivAt_comp_div (f := fun v => I.fn .sec (d + e * v)) hA2.self_of_nhds hQ
  refine ⟨⟨hExp, hPhase, hA2⟩, fun Φ hI => ⟨by tauto, ?_⟩⟩
  refine (((((((hB.const_mul (b * c * I.ln F)).fun_mul hW2).mul_const ((n + -2)⁻¹ * ((n + -1)⁻¹ * (e ^ 2)⁻¹))).fun_neg).fun_add
    (((hB.fun_mul hW1).fun_mul hG).mul_const ((n + -1)⁻¹ * e⁻¹))).fun_add
    (hI.const_mul ((e ^ 2 * (n + -2) ^ 2 + b ^ 2 * c ^ 2 * I.ln F ^ 2) * ((n + -2)⁻¹ * ((n + -1)⁻¹ * (e ^ 2)⁻¹)))))).congr_deriv ?_
  have hZ := L.fn.sec_ne _ hPhase.self_of_nhds
  have hShift1 := L.shift (v := I.fn .sec (d + e * t)) (e := n + -1)
    (r := P.pow (I.fn .sec (d + e * t)) n * (I.fn .sec (d + e * t))⁻¹) 1 (-1) hPow.self_of_nhds rfl (by push_cast; ring)
    (by simp)
  have hShift2 := L.shift (v := I.fn .sec (d + e * t)) (e := n + -2)
    (r := P.pow (I.fn .sec (d + e * t)) n * ((I.fn .sec (d + e * t)) ^ 2)⁻¹) 1 (-2) hPow.self_of_nhds rfl (by push_cast; ring)
    (by simp [zpow_neg, zpow_ofNat])
  simp only [Function.comp_apply]
  rw [hShift1.2, hShift2.2]
  simp only [L.fn.sec_eq, one_div]
  have hCircle := L.fn.sq (d + e * t)
  generalize I.ln F = l at *
  generalize P.pow F (c * (a + b * t)) = B at *
  generalize I.cos (d + e * t) = C at *
  generalize I.sin (d + e * t) = S at *
  field_simp
  generalize P.pow (1 / C) n = W
  linear_combination B * W * (n + -2) * e ^ 2 * (n + -1) * hCircle

def rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.heads
      rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.heads], fun E _ =>
    rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.heads
      rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors.heads], fun E _ =>
    rubi04_07_07Rule017ExpTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Keep the written divisors and logarithm domain, without selecting a range of orders. -/
def rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_07_07Rule018ExpTimesCscPowerReduction with
  id := "integration.rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:18"
  conditions := [.defined (.app1 .ln (.var "F")), .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 1), .ne (.var "n") (.int 2)] }

private theorem rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors_holds_of_laws
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.conditions
      rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.body rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.result rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.integrals := by
  intro env hc t hF
  simp [rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors, rubi04_07_07Rule018ExpTimesCscPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    L.pow.pow_two, L.pow.pow_neg_one] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
    env "n" = n at *
  obtain ⟨hlog, he, h1, h2⟩ := hc
  obtain ⟨hExp, hPhase, hPow⟩ := hF
  have hn1 : n + -(1 : 𝕜) ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.2 h1
  have hn2 : n + -(2 : 𝕜) ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.2 h2
  have hA1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (d + e * x)) (n + -(1 : 𝕜)) :=
    hPow.mono fun x h => L.pow.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hA2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (d + e * x)) (n + -(2 : 𝕜)) :=
    hPow.mono fun x h => L.pow.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hD1 := mul_ne_zero he hn1
  have hD2 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he) hn1) hn2
  have hB := (L.alg.const_base F (c * (a + b * t)) hlog).comp t
    ((hasDerivAt_const_add_const_mul_id a b t).const_mul c)
  have hP := hasDerivAt_const_add_const_mul_id d e t
  have hQ := (Toolkit.hasDerivAt_fieldInterpretation_csc L.fn (L.fn.csc_ne _ hPhase.self_of_nhds)).comp t hP
  have hG := (L.fn.cos (d + e * t)).comp t hP
  have hW1 := L.pow.hasDerivAt_comp_div (f := fun v => I.fn .csc (d + e * v)) hA1.self_of_nhds hQ
  have hW2 := L.pow.hasDerivAt_comp_div (f := fun v => I.fn .csc (d + e * v)) hA2.self_of_nhds hQ
  refine ⟨⟨hExp, hPhase, hA2⟩, fun Φ hI => ⟨by tauto, ?_⟩⟩
  refine (((((((hB.const_mul (b * c * I.ln F)).fun_mul hW2).mul_const ((n + -2)⁻¹ * ((n + -1)⁻¹ * (e ^ 2)⁻¹))).fun_neg).fun_add
    ((((hB.fun_mul hW1).fun_mul hG).mul_const ((n + -1)⁻¹ * e⁻¹)).fun_neg)).fun_add
    (hI.const_mul ((e ^ 2 * (n + -2) ^ 2 + b ^ 2 * c ^ 2 * I.ln F ^ 2) * ((n + -2)⁻¹ * ((n + -1)⁻¹ * (e ^ 2)⁻¹)))))).congr_deriv ?_
  have hZ := L.fn.csc_ne _ hPhase.self_of_nhds
  have hShift1 := L.shift (v := I.fn .csc (d + e * t)) (e := n + -1)
    (r := P.pow (I.fn .csc (d + e * t)) n * (I.fn .csc (d + e * t))⁻¹) 1 (-1) hPow.self_of_nhds rfl (by push_cast; ring)
    (by simp)
  have hShift2 := L.shift (v := I.fn .csc (d + e * t)) (e := n + -2)
    (r := P.pow (I.fn .csc (d + e * t)) n * ((I.fn .csc (d + e * t)) ^ 2)⁻¹) 1 (-2) hPow.self_of_nhds rfl (by push_cast; ring)
    (by simp [zpow_neg, zpow_ofNat])
  simp only [Function.comp_apply]
  rw [hShift1.2, hShift2.2]
  simp only [L.fn.csc_eq, one_div]
  have hCircle := L.fn.sq (d + e * t)
  generalize I.ln F = l at *
  generalize P.pow F (c * (a + b * t)) = B at *
  generalize I.sin (d + e * t) = C at *
  generalize I.cos (d + e * t) = S at *
  field_simp
  generalize P.pow (1 / C) n = W
  linear_combination B * W * (n + -2) * e ^ 2 * (n + -1) * hCircle

def rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.heads
      rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.heads], fun E _ =>
    rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.heads
      rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors.heads], fun E _ =>
    rubi04_07_07Rule018ExpTimesCscPowerReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
