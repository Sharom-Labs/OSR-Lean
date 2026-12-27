module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules013To016AndUnreleasedRules031To032
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules013To016OfQuadraticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.QuarticRegularLogarithm

/-!
# `(A + B x²)/((d + e x²) √(a + c x⁴))` for `c A² = a B²` over ℝ

The closed form holds with one logarithm that has a value wherever the integrand has one. The argument of the printed inverse hyperbolic
tangent can pass `1`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- RUBI 1.2.2.7 #16 with one logarithm of an absolute value, which has a value wherever the integrand has one. -/
def rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected : CalculusRule := { rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
  id := rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "RegularLogarithmCorrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "B") (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "B") (.var "d"))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "A") (.var "e")) (.app2 .mul (.var "B") (.var "d"))) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.app2 .add (.app2 .mul (.var "A") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "B") (.var "d"))))) (.pow (.var "x") (.int 4)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "A") (.int 2))) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "B") (.var "d"))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "A") (.var "e")) (.app2 .mul (.var "B") (.var "d"))) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.app2 .add (.app2 .mul (.var "A") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "B") (.var "d"))))) (.pow (.var "x") (.int 4)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "A") (.int 2))) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))))) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.pow (.int 2) (.int (-1)))])) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "A")) (.var "B")) (.var "d")) (.var "e")) (.pow (.pow (.app2 .add (.app2 .mul (.var "A") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "B") (.var "d")))) (.int 2)) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.pow (.int 2) (.int (-1)))]))))))
  description := "Rubi 4.17.3.0 1.2.2.7 #16, with a logarithm that is regular where the integrand is" }

/-- The heads `rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected` uses, with their registered meanings. -/
def rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected.heads : List HeadSemantics := [OSR.Heads.ellipticF, OSR.Heads.ellipticPi]

/-- Instance: `A = B = a = c = d = 1`, `e = -2`, at `x = 1`. -/
theorem rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected.heads rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected.heads, Heads.ellipticF, Heads.ellipticPi], fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hE1 : E.Admits HeadSemantics.real [Heads.ellipticPi] := fun h hh => hE h (by simp at hh; simp [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected.heads, hh])
  have hE2 : E.Admits HeadSemantics.real [Heads.ellipticF] := fun h hh => hE h (by simp at hh; simp [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected.heads, hh])
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE1 n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE1 n φ m).2
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE2).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE2).dom
  simp [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormRegularLogarithmCorrected, rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, hAB, ⟨-, hBA⟩, ⟨-, hKp⟩, A0, B0, d0, e0, a0, c0⟩ := hcs
  have hBA := Real.sqrt_ne_zero'.1 hBA
  have hKp := Real.sqrt_ne_zero'.1 hKp
  obtain ⟨G, hG⟩ : ∃ f : ℝ → ℝ, ∀ v, a + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq, hqq⟩ : ∃ q, 0 < q ∧ √(B * A⁻¹) = q := ⟨_, Real.sqrt_pos.2 hBA, rfl⟩
  have hq2 : B * A⁻¹ = q ^ 2 := by rw [← hqq, Real.sq_sqrt hBA.le]
  have hB : B = q ^ 2 * A := by rw [← hq2]; field_simp
  have hcq : c = a * q ^ 4 := by
    have : A ^ 2 * (c - a * q ^ 4) = 0 := by rw [hB] at hAB; linear_combination hAB
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have h : ∀ᶠ v in 𝓝 t, 0 < a + c * v ^ 4 ∧ d + e * v ^ 2 ≠ 0 := hF.2.mono fun v hv => by
    have := ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have h1 : a * (1 + q ^ 4 * t ^ 4) < 0 := mul_neg_of_neg_of_pos ha (by positivity)
    have := h.self_of_nhds.1
    rw [hcq] at this; linarith
  have hde : d * e < 0 := by
    have h1 : -(c * d * e⁻¹) + -(a * e * d⁻¹) = -(a * (q ^ 4 * d ^ 2 + e ^ 2)) / (d * e) := by rw [hcq]; field_simp; ring
    have h2 : 0 < a * (q ^ 4 * d ^ 2 + e ^ 2) := by positivity
    rw [h1] at hKp
    by_contra h3
    have h4 : 0 < d * e := lt_of_le_of_ne (not_lt.1 h3) (mul_ne_zero d0 e0).symm
    exact absurd hKp (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) h4.le))
  obtain ⟨K, hK0, hKK⟩ : ∃ K, 0 < K ∧ √(-(c * d * e⁻¹) + -(a * e * d⁻¹)) = K := ⟨_, Real.sqrt_pos.2 hKp, rfl⟩
  have hK : K ^ 2 = -(c * d * e⁻¹) + -(a * e * d⁻¹) := by rw [← hKK, Real.sq_sqrt hKp.le]
  have hm : A * e + -(B * d) = A * (e - q ^ 2 * d) := by rw [hB]; ring
  have hE0 : e - q ^ 2 * d ≠ 0 := fun h => by
    have : e = q ^ 2 * d := by linarith
    rw [this] at hde; nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg d)]
  have hm0 : ¬A * e + -(B * d) = 0 := by rw [hm]; exact mul_ne_zero A0 hE0
  have hn : -(2 * A * B * d * e * ((A * e + -(B * d)) ^ 2)⁻¹) = -2 * (q ^ 2 * d) * e / (e - q ^ 2 * d) ^ 2 := by
    rw [hm, hB]; field_simp
  have l1 : ∀ v, a * (A * d * (A * e + -(B * d)) + -((A * e + B * d) ^ 2 * v ^ 2) + -(B * e * (A * e + -(B * d)) * v ^ 4)) + 2 * A ^ 2 * d * e * K * v * √(a + c * v ^ 4) =
      A ^ 2 * (a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * v ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * v ^ 4) + 2 * d * e * K * v * √(a + c * v ^ 4)) := fun v => by
    rw [hB]; ring
  have l2 : ∀ v, a * (A * d * (A * e + -(B * d)) + -((A * e + B * d) ^ 2 * v ^ 2) + -(B * e * (A * e + -(B * d)) * v ^ 4)) + -(2 * A ^ 2 * d * e * K * v * √(a + c * v ^ 4)) =
      A ^ 2 * (a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * v ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * v ^ 4) - 2 * d * e * K * v * √(a + c * v ^ 4)) := fun v => by
    rw [hB]; ring
  have hv : ∀ v, 0 < a + c * v ^ 4 → d + e * v ^ 2 ≠ 0 →
      a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * v ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * v ^ 4) + 2 * d * e * K * v * √(a + c * v ^ 4) ≠ 0 ∧
      a * (d * (e - q ^ 2 * d) - (e + q ^ 2 * d) ^ 2 * v ^ 2 - q ^ 2 * e * (e - q ^ 2 * d) * v ^ 4) - 2 * d * e * K * v * √(a + c * v ^ 4) ≠ 0 := fun v h1 h2 =>
    mul_ne_zero_iff.1 (regular_logarithm_product hcq d0 e0 h1.le hK ▸
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 h2)) (regular_logarithm_factor_pos hq hde).ne')
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 A0
  have hf : ∀ v, 0 < a + c * v ^ 4 → 0 ≤ (a + c * v ^ 4) * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) ∧
      √((a + c * v ^ 4) * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹)) = √(a + c * v ^ 4) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => sqrt_quartic_mul_inv_one_add_sq_sq (A := fun v => a + c * v ^ 4) (q := q) (t := v) ha hv
  have hm2 : (2⁻¹ : ℝ) < 1 := by norm_num
  have hKn : 0 ≤ -(c * d * e⁻¹) + -(a * e * d⁻¹) := hKp.le
  have hKl : a * e * d⁻¹ ≤ -(c * d * e⁻¹) := by linarith
  simp only [hqq, hKK, hn, l1, l2]
  have dom : ∀ᶠ v in 𝓝 t, _ := h.mono fun v hv' => And.intro hv' (hv v hv'.1 hv'.2)
  refine ⟨?_, ?_⟩
  · have q0 := hq.ne'
    have K0 := hK0.ne'
    repeat' apply And.intro
    all_goals first
      | exact .inl ‹_›
      | exact hKl
      | exact hBA.le
      | exact .inl ⟨⟨d0, e0⟩, K0⟩
      | exact dom.mono fun v h => h.1.1.le
      | exact dom.mono fun v h => .inl (mul_ne_zero hA2 h.2.2)
      | exact dom.mono fun v h => mul_pos (abs_pos.2 (mul_ne_zero hA2 h.2.1)) (inv_pos.2 (abs_pos.2 (mul_ne_zero hA2 h.2.2)))
      | exact dom.mono fun v h => (hf v h.1.1).1
      | exact dom.mono fun v h => .inl ⟨⟨⟨d0, e0⟩, q0⟩, (Real.sqrt_pos.2 h.1.1).ne'⟩
      | exact .of_forall fun v => Heads.realEllipticDomain_of_lt_one hm2 _
      | exact .of_forall fun v => .inl ⟨a0, by positivity⟩
      | exact dom.mono fun v h => (hasDerivAt_ellipticPi_two_mul_arctan (q := q) (A := fun v => a + c * v ^ 4) ha h.1.1 hm2 (reciprocal_characteristic_lt_one hq hde)
          (by rw [hcq]; ring)).1
  · refine ((hasDerivAt_regular_logarithm_add_elliptic ha hq hcq hde h.self_of_nhds.1 hK0 hK h.self_of_nhds.2 A).congr_of_eventuallyEq
      (dom.mono fun v h => ?_)).congr_deriv (by rw [hB]; ring)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    dsimp only
    rw [(hf v h1).2, Real.log_mul (abs_ne_zero.2 (mul_ne_zero hA2 h3)) (inv_ne_zero (abs_ne_zero.2 (mul_ne_zero hA2 h4))), Real.log_inv, Real.log_abs, Real.log_abs,
      Real.log_mul hA2 h3, Real.log_mul hA2 h4, hm]
    have r1 := (Real.sqrt_pos.2 h1).ne'
    have r2 := (Real.sqrt_pos.2 ha).ne'
    have r3 : 1 + q ^ 2 * v ^ 2 ≠ 0 := by positivity
    generalize Real.log (_ + _) = L1
    generalize Real.log (_ - _) = L2
    generalize √(a + c * v ^ 4) = X at *
    generalize √a = Y at *
    generalize Heads.realEllipticPi _ _ _ = Z1
    generalize Heads.realEllipticF _ _ = Z2
    rw [hB]
    field_simp
    ring

/-- The sample `e = -2`, and 1 for the other coefficients. -/
def quarticEllipticPiSample : String → ℝ := fun s => if s = "e" then -2 else 1

/-- The printed rule fails over ℝ at `A = B = a = c = d = 1`, `e = -2` and `x = 1`: the integrand is defined there, and the argument of the
printed inverse hyperbolic tangent is `√(5/4) > 1`. -/
theorem rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_not_holds_real : ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.heads rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) quarticEllipticPiSample c := by
    norm_num [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, quarticEllipticPiSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one, intValue?_two_real, intValue?_neg_one_real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update quarticEllipticPiSample "x" v) rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.body := by
    have c1 : ContinuousAt (fun v : ℝ => 1 + -(2 * v ^ 2)) 1 := by fun_prop
    filter_upwards [c1.eventually_ne (show 1 + -(2 * (1 : ℝ) ^ 2) ≠ 0 by norm_num)] with x hx
    have h4 : 0 < 1 + x ^ 4 := by positivity
    norm_num [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, quarticEllipticPiSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      K.pow_two, pow_four_real, pow_four_defined_iff_true, intValue?_neg_one_real, intValue?_two_real, h4.le, (Real.sqrt_pos.2 h4).ne', hx]
  have bad := (h.2 E hE quarticEllipticPiSample hc 1 hF).1.self_of_nhds
  norm_num [rubi01_02_02_07Rule016QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, quarticEllipticPiSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_four_real, pow_four_defined_iff_true,
    K.pow_neg_one, K.pow_two, intValue?_neg_one_real, intValue?_two_real] at bad
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have h5 : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have := bad.1.2
  rw [div_eq_mul_inv, mul_assoc, h2] at this
  linarith

end OSR.Rubi
