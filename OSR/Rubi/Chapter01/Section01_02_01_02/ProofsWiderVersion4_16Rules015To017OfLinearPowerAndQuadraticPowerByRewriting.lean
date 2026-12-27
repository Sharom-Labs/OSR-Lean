module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.HalfIntegerExponentLaws
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Wider Rubi parameter ranges -/

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.pow (.var "c") (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private def rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1 : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.pow (.var "c") (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.int 0)] }

private theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.conditions rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.body
      rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.result
      rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, hm, -, -, -, -, -, hc, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := exists_eq_intCast_of_toInt? hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain rfl : m = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    field_simp at hn
    linear_combination hn
  rw [hn]
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (Toolkit.mul_linear_sq_eq_mul_quadratic (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination P.pow (a + b * t + c * t ^ 2) p * k * hs -
    P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

private theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .real :=
  rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests_holds_off_all_cuts : OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_complex

open OSR.Calculus in
/-- `rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.withConstantsOffCut with id := "integration.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut" }

/-- The heads of `rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut`. -/
noncomputable def OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun k => if k = "b" then 2 else if k = "m" then 2 else if k = "x" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "b" then 2 else if k = "m" then 2 else if k = "x" then 3 else 1
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi

/-- The formula on a chart without the old selection tests. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests : OSR.Calculus.CalculusRule :=
  { OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.pow (.var "c") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.int 0)] }

noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

private def rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1 : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.pow (.var "c") (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.int 0)] }

private theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.conditions rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.body
      rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.result
      rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, hm, -, -, -, -, -, hc, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := exists_eq_intCast_of_toInt? hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨k, rfl, hk⟩ : ∃ k : 𝕜, m = k + 1 ∧ k = ((2 * n : ℤ) : 𝕜) := by
    refine ⟨m + -1, by ring, ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  simp only [add_neg_cancel_right] at hn ⊢
  rw [hn]; subst hk
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (Toolkit.mul_linear_sq_eq_mul_quadratic (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn, K.pow_add_one _ hD0]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * k * hs -
    (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

private theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_real : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .real :=
  rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_complex : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests_holds_off_all_cuts : OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_complex

open OSR.Calculus in
/-- `rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.withConstantsOffCut with id := "integration.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut" }

/-- The heads of `rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut`. -/
noncomputable def OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests_holds_real : OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1) rfl []
    (by simp [OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests, OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1]) (by simp)
    rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTestsAdapterBase1_holds_real

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℂ := fun k => if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  exact ⟨⟨0, by norm_num⟩, fun hn => (hn 1 (by norm_num)).elim⟩

end OSR.Rubi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The widened chart applies at a point the old test excludes. -/
example :
    let env : String → ℝ := fun k => if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.conditions := by
  norm_num [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingWithFewerSelectionTests, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im, Real.one_rpow, Complex.one_cpow, Real.rpow_natCast, Complex.cpow_natCast,
    intValue?_eq_some_iff]
  exact ⟨⟨0, by norm_num⟩, fun hn => (hn 1 (by norm_num)).elim⟩

end OSR.Rubi
