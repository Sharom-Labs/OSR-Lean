module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_04.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRule035XPowerTimesBinomialTimesTrinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRule036XPowerTimesBinomialTimesBinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules027To038OfXPowerTimesBinomialTimesPower
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section

/-! # Weighted binomial and trinomial power reductions -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The weighted power recurrence with just the exponent relation and written divisors. -/
def rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy with
    id := "integration.rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:37"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

private theorem rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors.conditions
      rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors.body
      rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors.result rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, hs, hc⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := (((K.hasDerivAt_const_mul_pow_div hXr.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_zpow_trinomial a b c N ht))).const_mul (e * (f ^ N * f⁻¹) *
      (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (-(f ^ N * (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_real :
    rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_complex :
    rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A defined input that fails the old positive monomial-order test. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2
      else if key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy.conditions := by
  norm_num [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals first | exact ⟨-1, by norm_num⟩ | exact ⟨1, by norm_num⟩

/-- The weighted power recurrence with just the exponent relation and written divisors. -/
def rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy with
    id := "integration.rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:38"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

private theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors.conditions
      rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors.body
      rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors.result rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, hs, hc⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by first | tauto | (simp only [ne_eq, pow_eq_zero_iff two_ne_zero] at *; tauto), fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := (((K.hasDerivAt_const_mul_pow_div hXr.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_add_mul_zpow_two_mul a c N ht))).const_mul (e * (f ^ N * f⁻¹) *
      (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (-(f ^ N * (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors_holds_real :
    rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors_holds_complex :
    rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- A defined input that fails the old positive monomial-order test. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2
      else if key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy.conditions := by
  norm_num [rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopyWithWrittenDivisors, rubi01_02_03_04Rule036XPowerTimesBinomialTimesBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals first | exact ⟨-1, by norm_num⟩ | exact ⟨1, by norm_num⟩

end OSR.Rubi
