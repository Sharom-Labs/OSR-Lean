module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutConjugateRadicands
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # The exterior real chart of the cosecant substitution -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace Section04_05_01_02

def exteriorAngle : Expr := .app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))

def exteriorCsc : Expr := .app1 .csc exteriorAngle

def exteriorCot : Expr := .app1 .cot exteriorAngle

def exteriorCoordinate : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") exteriorCsc)

def exteriorScale : Expr := .app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))

end Section04_05_01_02

open Section04_05_01_02

private theorem exterior_geometry {a b c k : ℝ} (ha : a ≠ 0) (hab : a ^ 2 = b ^ 2)
    (hc : c ^ 2 = 1 + k ^ 2) (hk : k ≠ 0) :
    a + b * c ≠ 0 ∧ (a + b * c) - 2 * a ≠ 0 ∧
      √|a + b * c| * √|(a + b * c) - 2 * a| = |a| * |k| := by
  have hsq : (a + b * c) * ((a + b * c) - 2 * a) = a ^ 2 * k ^ 2 := by
    linear_combination -(c ^ 2) * hab + a ^ 2 * hc
  have hn : (a + b * c) * ((a + b * c) - 2 * a) ≠ 0 := by
    rw [hsq]
    exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hk)
  refine ⟨(mul_ne_zero_iff.mp hn).1, (mul_ne_zero_iff.mp hn).2, ?_⟩
  rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul, hsq, abs_of_nonneg (by positivity),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]

private theorem eventually_defined_power {g : ℝ → ℝ} {t p : ℝ} (hd : ContinuousAt g t)
    (h : RealPowerIsDefined (g t) p) : ∀ᶠ v in 𝓝 t, RealPowerIsDefined (g v) p := by
  rcases h with h | ⟨h, k, hk⟩
  · exact (hd.eventually_const_lt h).mono fun _ h => Or.inl h
  · exact (hd.eventually_ne h).mono fun _ h => Or.inr ⟨h, k, hk⟩

private theorem eventually_signed_unit {g : ℝ → ℝ} {t : ℝ} (hd : ContinuousAt g t) (ht : g t ≠ 0) :
    (fun x => g x * |g x|⁻¹) =ᶠ[𝓝 t] fun _ => g t * |g t|⁻¹ := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · filter_upwards [hd.eventually_lt_const hn] with x hx
    rw [abs_of_neg hx, abs_of_neg hn, inv_neg, inv_neg, mul_neg, mul_neg,
      mul_inv_cancel₀ hx.ne, mul_inv_cancel₀ hn.ne]
  · filter_upwards [hd.eventually_const_lt hp] with x hx
    rw [abs_of_pos hx, abs_of_pos hp, mul_inv_cancel₀ hx.ne', mul_inv_cancel₀ hp.ne']

/-- Absolute roots handle both real ranges; only the isolated cotangent zeros are excluded. -/
def rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal : CalculusRule :=
  { rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected with
    id := "integration.rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal"
    conditions := [.ne (.var "a") (.int 0), .eq (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)),
      .ne (.var "f") (.int 0)]
    excluded := [exteriorCot]
    offCutComplex := []
    result := .app2 .mul (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .abs (.var "a"))) (.pow (.var "f") (.int (-1))))
      (.app2 .mul exteriorCot (.pow (.app1 .abs exteriorCot) (.int (-1))))) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul exteriorScale (.app2 .sub (.var "x") (.var "a"))) (.var "n")))
      (.pow (.app2 .mul (.app2 .mul (.app2 .sub (.var "x") (.var "a")) (.app2 .root (.app1 .abs (.var "x")) (.int 2)))
        (.app2 .root (.app1 .abs (.app2 .sub (.var "x") (.app2 .mul (.int 2) (.var "a")))) (.int 2))) (.int (-1))))]
    description := "Real cosecant substitution with absolute roots and isolated turning points" }

def rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal.heads : List HeadSemantics := []

open Lean.Parser.Tactic in
local macro "read_exterior_csc" loc:(location)? : tactic =>
  `(tactic| simp [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal,
    rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected, exteriorAngle,
    exteriorCsc, exteriorCot, exteriorCoordinate, exteriorScale,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, ExcludedExpressionsNonzeroNear, realWithHeads_pow, pow_defined_iff_real, Real.rpow_two,
    Real.rpow_neg_one, Real.rpow_one, intValue_real_two, intValue_real_neg_one,
    ← one_div, intValue_real_half_eq_none] $[$loc]?)

theorem rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal_holds_real :
    rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal.HoldsForAllExponentsWithHeads
      rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_real_of_one_excluded_expression ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal.heads])
    fun E => ⟨?_, substitutionHoldsForAllExponents_excludedExpressionsNonzero.2 ?_⟩
  · intro env hc t hF e he
    obtain rfl := List.mem_singleton.1 he
    read_exterior_csc at hc hF ⊢
    have hs := hF.1.1
    have hst := hs.self_of_nhds
    have dk := (hasDerivAt_real_csc_linear_and_cot_linear (env "e") (env "f") t hst).2
    have hcsc : RealFunctions.csc (env "e" + env "f" * t) ≠ 0 := by simpa [RealFunctions.csc, one_div] using inv_ne_zero hst
    have hdk : ∀ᶠ v in 𝓝[≠] t, Real.cot (env "e" + env "f" * v) ≠ 0 :=
      eventually_ne_zero_of_hasDerivAt dk fun _ => mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hcsc)) hc.2.2
    exact ⟨hs.filter_mono nhdsWithin_le_nhds, hdk⟩
  · intro env hc t hF
    read_exterior_csc at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
    obtain ⟨ha, hab, hf⟩ := hc
    have hb : b ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at hab; exact ha ((pow_eq_zero_iff two_ne_zero).1 hab)
    have hs := hF.2.1
    have hst := hs.self_of_nhds
    have hk := hF.2.2.self_of_nhds
    let c := RealFunctions.csc (e + f * t)
    let k := Real.cot (e + f * t)
    let u := a + b * c
    have hbc : b * c ≠ 0 := mul_ne_zero hb (by simpa [c, RealFunctions.csc, one_div] using inv_ne_zero hst)
    have huSub : u - a = b * c := by dsimp [u]; ring
    have he : d * (1 / b) * (u - a) = d * c := by rw [huSub]; field_simp
    obtain ⟨hu, hi, hroots⟩ := exterior_geometry ha hab (real_csc_sq_eq_one_add_cot_sq _ hst) hk
    have hm := eventually_defined_power continuousAt_id hF.1.1.2.self_of_nhds
    have hn := eventually_defined_power
      (show ContinuousAt (fun x => d * (1 / b) * (x - a)) u by fun_prop)
      (he ▸ hF.1.2.2.self_of_nhds : RealPowerIsDefined (d * (1 / b) * (u - a)) n)
    have hden : ∀ᶠ x in 𝓝 u, (x - a ≠ 0 ∧ x ≠ 0) ∧ x - 2 * a ≠ 0 := by
      have h1 := (show ContinuousAt (fun x => x - a) u by fun_prop).eventually_ne (huSub ▸ hbc)
      have h2 := (show ContinuousAt (fun x => x - 2 * a) u by fun_prop).eventually_ne hi
      exact (h1.and (continuousAt_id.eventually_ne hu)).and h2
    have ⟨dc, dk⟩ := hasDerivAt_real_csc_linear_and_cot_linear e f t hst
    have du := (dc.const_mul b).const_add a
    have hlocal := eventually_signed_unit dk.continuousAt hk
    refine ⟨⟨hs, ⟨hm, Or.inl hb, hn⟩, hden.mono fun _ h => Or.inl h⟩, fun Φ hΦ =>
      ⟨⟨Or.inl hf, hs, hF.2.2.mono fun _ h => Or.inl h⟩, ?_⟩⟩
    simp only [one_div] at hΦ ⊢
    have D := (hΦ.comp t du).const_mul (-(|a| * f⁻¹ * (k * |k|⁻¹)))
    refine (D.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change -(|a| * f⁻¹ * (k * |k|⁻¹)) *
          (u ^ m * (d * b⁻¹ * (b * c)) ^ n * (b * c * √|u| * √|u - 2 * a|)⁻¹ * (b * (-(c * k) * f))) =
          u ^ m * (d * c) ^ n
      change √|u| * √|u - 2 * a| = |a| * |k| at hroots
      have hsc : d * b⁻¹ * (b * c) = d * c := by field_simp
      rw [show b * c * √|u| * √|u - 2 * a| = b * c * (|a| * |k|) by rw [← hroots]; ring, hsc]
      have hc0 := (mul_ne_zero_iff.mp hbc).2
      have ha0 := abs_ne_zero.mpr ha
      have hk0 : |k| ≠ 0 := abs_ne_zero.mpr hk
      have hk2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
      field_simp [ha0, hf, hb, hc0, hk0]
      rw [hk2]
    · filter_upwards [hlocal] with x hx
      change Real.cot (e + f * x) * |Real.cot (e + f * x)|⁻¹ = k * |k|⁻¹ at hx
      simp only [Function.comp_apply, hx, neg_mul, mul_neg]
      rfl

/-- The positive range includes the fractional-power integrand `(2 + 2 csc x)^(1/2) * (3 csc x)^(1/2)`. -/
private theorem exterior_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then 0 else if s = "x" then Real.pi / 6
      else if s = "a" ∨ s = "b" then 2 else if s = "d" then 3 else if s = "m" ∨ s = "n" then 1 / 2 else 1
    let r := rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body := by
  read_exterior_csc
  norm_num [RealFunctions.csc, Real.sin_pi_div_six, RealPowerIsDefined]

/-- The negative range includes a fractional weight on a negative cosecant, with `d < 0`. -/
private theorem negative_range_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then 0 else if s = "x" then -(Real.pi / 6)
      else if s = "a" ∨ s = "b" then 2 else if s = "d" then -3 else if s = "n" then 1 / 2 else 1
    let r := rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  read_exterior_csc
  norm_num [RealFunctions.csc, Real.sin_pi_div_six, RealPowerIsDefined]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
