module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TwoIntegralExpansion

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section04_01_03_01.sqrt_quotients_partial_fraction_identity (a b c d s A B : ℝ)
    (g0 : b * c + a * d = 0)
    (g1 : a ^ 2 + -b ^ 2 = 0)
    (hw : (0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0)
    : (¬a = 0 ∧ ¬b = 0) ∧ (¬c = 0 ∧ ¬d = 0) ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ c + d * s ∧ 0 ≤ a + b * s ∧ ¬√(a + b * s) = 0) ∧ (A + B * s) * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) = (A * b + a * B) * ((b)⁻¹ * ((a)⁻¹ * (1 / 2))) * (√(a + b * s) * (√(c + d * s))⁻¹) + (B * c + A * d) * ((d)⁻¹ * ((c)⁻¹ * (1 / 2))) * (√(c + d * s) * (√(a + b * s))⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have ha : a ≠ 0 := by intro h; subst a; simp_all
  have hb : b ≠ 0 := by intro h; subst b; simp_all
  have hc : c ≠ 0 := by intro h; subst c; simp_all
  have hd : d ≠ 0 := by intro h; subst d; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.body (rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.integrals[0]!).2 (rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions[0]! ∈ rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions[1]! ∈ rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion])
  norm_num [rubi04_01_03_01Rule004LinearInSinOverTwoSqrtsOfLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  exact Section04_01_03_01.sqrt_quotients_partial_fraction_identity _ _ _ _ _ _ _ g0 g1 hw

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting.Holds .real := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  norm_num [rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting, Defined, eval, FieldInterpretation.real] at h ⊢
  exact ⟨h, by ring⟩

theorem rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting_holds_complex_integer_exponents : rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting.Holds .complex := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  norm_num [rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting, Defined, eval, FieldInterpretation.complex] at h ⊢
  exact ⟨h, by ring⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting.conditions
      rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting.body rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting.result
      rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨q1, q2, M, hM⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨h1, h2⟩ := hF
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) = (a * c) * I.cos
    (e + f * x) ^ 2 := by
    intro x
    linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * q1 - a * c * fc.sq
      (e + f * x)
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2] with x h1 h2 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x, h0] at h
    simp at h
  refine ⟨⟨hv.mono fun x h => K.int_defined _ _ h, h2.mono fun x h => K.defined_of_eq_add_int (-M) h
    (by push_cast; ring)⟩, fun Φ h => ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t)
  simp only [mul_zpow] at e2
  rw [K.pow_eq_pow_mul_zpow (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.sin (e + f * t)) n * (A + B * I.sin (e + f * t)) * e2
    | linear_combination P.pow (c + d * I.sin (e + f * t)) n * (A + B * I.sin (e + f * t)) * e2
    | grind

theorem rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting_holds_real : rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting_holds_complex : rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_03_01Rule021PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule006SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.3.1 #3: rewriting as another integral. -/
theorem rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting.conditions rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting.body
      rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting.result rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hb10
  grind

theorem rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting_holds_real : rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting_holds_complex : rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule003PowerOfLinearInSinTimesTwoFactorsOfLinearInSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

end OSR.Rubi
