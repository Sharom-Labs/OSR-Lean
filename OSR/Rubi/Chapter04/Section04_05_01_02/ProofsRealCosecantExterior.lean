module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutConjugateRadicands
public import OSR.HeadSemantics
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealPowers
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

def exteriorRadicand : Expr := .app2 .sub exteriorCoordinate (.app2 .mul (.int 2) (.var "a"))

def exteriorScale : Expr := .app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))

end Section04_05_01_02

open Section04_05_01_02

private theorem exterior_chart {a b e f : ℝ} (ha : 0 < a) (hab : a ^ 2 = b ^ 2) (hf : f ≠ 0) :
    ∃ t, Real.sin (e + f * t) ≠ 0 ∧ 0 < a + b * RealFunctions.csc (e + f * t) - 2 * a := by
  have hsign : b = a ∨ b = -a := by
    have he : (b - a) * (b + a) = 0 := by linear_combination -hab
    rcases mul_eq_zero.mp he with h | h <;> [left; right] <;> linarith
  rcases hsign with rfl | rfl
  · refine ⟨(Real.pi / 6 - e) / f, ?_⟩
    rw [show e + f * ((Real.pi / 6 - e) / f) = Real.pi / 6 by field_simp; ring, RealFunctions.csc,
      Real.sin_pi_div_six]
    constructor
    · norm_num
    · norm_num; linarith
  · refine ⟨(- (Real.pi / 6) - e) / f, ?_⟩
    rw [show e + f * ((-(Real.pi / 6) - e) / f) = -(Real.pi / 6) by field_simp; ring,
      RealFunctions.csc, Real.sin_neg, Real.sin_pi_div_six]
    constructor
    · norm_num
    · norm_num; linarith

private theorem exterior_geometry {a b t k : ℝ} (ha : 0 < a) (hab : a ^ 2 = b ^ 2)
    (hc : t ^ 2 = 1 + k ^ 2) (hu : 0 < (a + b * t) - 2 * a) :
    0 < a + b * t ∧ 0 < (a + b * t) - a ∧ k ≠ 0 ∧
      √(a + b * t) * √((a + b * t) - 2 * a) = a * |k| := by
  have hx : 0 < a + b * t := by linarith
  have hsq : (a + b * t) * ((a + b * t) - 2 * a) = a ^ 2 * k ^ 2 := by
    linear_combination -(t ^ 2) * hab + a ^ 2 * hc
  have hpos := mul_pos hx hu
  have hk : k ≠ 0 := by intro h; simp [h] at hsq; rcases hsq with h0 | h0 <;> linarith
  refine ⟨hx, by linarith, hk, ?_⟩
  rw [← Real.sqrt_mul hx.le, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs, abs_of_pos ha]

private theorem eventually_signed_unit {g : ℝ → ℝ} {t : ℝ} (hd : ContinuousAt g t) (ht : g t ≠ 0) :
    (fun x => g x * |g x|⁻¹) =ᶠ[𝓝 t] fun _ => g t * |g t|⁻¹ := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · filter_upwards [hd.eventually_lt_const hn] with x hx
    rw [abs_of_neg hx, abs_of_neg hn, inv_neg, inv_neg, mul_neg, mul_neg,
      mul_inv_cancel₀ hx.ne, mul_inv_cancel₀ hn.ne]
  · filter_upwards [hd.eventually_const_lt hp] with x hx
    rw [abs_of_pos hx, abs_of_pos hp, mul_inv_cancel₀ hx.ne', mul_inv_cancel₀ hp.ne']

/-- Replace the incompatible conjugate root by the exterior real root and a locally constant sign. -/
def rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal : CalculusRule :=
  { rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected with
    id := "integration.rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal"
    conditions := [.gt (.var "a") (.int 0), .eq (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)),
      .ne (.var "f") (.int 0), .defined (.pow exteriorScale (.var "n"))]
    offCutReal := [exteriorRadicand]
    offCutComplex := []
    result := .app2 .mul (.app2 .mul
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "f") (.int (-1))))
        (.pow exteriorScale (.var "n")))
      (.app2 .mul exteriorCot (.pow (.app1 .abs exteriorCot) (.int (-1))))) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .sub (.var "x") (.var "a")) (.var "n")))
      (.pow (.app2 .mul (.app2 .mul (.app2 .sub (.var "x") (.var "a")) (.app2 .root (.var "x") (.int 2)))
        (.app2 .root (.app2 .sub (.var "x") (.app2 .mul (.int 2) (.var "a"))) (.int 2))) (.int (-1))))]
    description := "Exterior real cosecant substitution on either side of a turning point" }

def rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal.heads : List HeadSemantics := []

open Lean.Parser.Tactic in
local macro "read_exterior_csc" loc:(location)? : tactic =>
  `(tactic| simp [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal,
    rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected, exteriorAngle,
    exteriorCsc, exteriorCot, exteriorCoordinate, exteriorRadicand, exteriorScale,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, CalculusRule.awayFromBranchCuts,
    undefinedOnBranchCutsOf, realWithHeads_pow, pow_defined_iff_real, Real.rpow_two,
    Real.rpow_neg_one, Real.rpow_one, intValue_real_two, intValue_real_neg_one,
    ← one_div, intValue_real_half_eq_none] $[$loc]?)

theorem rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal_holds_real :
    rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal.HoldsForAllExponentsWithHeads
      rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal.heads], fun E _ => ⟨?_, ?_⟩⟩
  · intro env hc hF
    read_exterior_csc at hc ⊢
    generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
    obtain ⟨ha, hab, hf, -, hscale⟩ := hc
    obtain ⟨t, ht, hx⟩ := exterior_chart (e := e) ha hab hf
    have hd := (hasDerivAt_real_csc_linear_and_cot_linear e f t ht).1
    have hu : ContinuousAt (fun x => a + b * RealFunctions.csc (e + f * x) - 2 * a) t :=
      (continuousAt_const.add (hd.continuousAt.const_mul b)).sub continuousAt_const
    have hs : ∀ᶠ x in 𝓝 t, Real.sin (e + f * x) ≠ 0 :=
      (show ContinuousAt (fun x => Real.sin (e + f * x)) t by fun_prop).eventually_ne ht
    have hp := hu.eventually_const_lt hx
    have hA : ∀ᶠ x in 𝓝 t, RealPowerIsDefined (a + b * RealFunctions.csc (e + f * x)) m :=
      hp.mono fun x h => Or.inl (by linarith)
    have hb : b ≠ 0 := by intro h; rw [h] at hab; nlinarith
    have hD : ∀ᶠ x in 𝓝 t, RealPowerIsDefined (d * RealFunctions.csc (e + f * x)) n := by
      filter_upwards [hp] with x hx
      rw [show d * RealFunctions.csc (e + f * x) = (d * (1 / b)) * (b * RealFunctions.csc (e + f * x)) by field_simp]
      exact (RealRule.mul_rpow hscale (Or.inl (by linarith))).1
    exact ⟨t, ⟨⟨hs, hA⟩, hs, hD⟩, hs, hp.mono fun _ h => Or.inl h⟩
  · intro env hc t hF
    read_exterior_csc at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
    obtain ⟨ha, hab, hf, hbdef, hscale⟩ := hc
    have hb : b ≠ 0 := by intro h; rw [h] at hab; nlinarith
    have hs := hF.2.1
    have hst := hs.self_of_nhds
    have hcut := hF.2.2.self_of_nhds.resolve_right fun h => h.2.elim one_half_ne_int
    let c := RealFunctions.csc (e + f * t)
    let k := Real.cot (e + f * t)
    let u := a + b * c
    obtain ⟨hu, hv, hk, hroots⟩ := exterior_geometry ha hab (real_csc_sq_eq_one_add_cot_sq _ hst) hcut
    have hn : ∀ᶠ x in 𝓝 u, 2 * a < x := lt_mem_nhds (sub_pos.mp hcut)
    have ⟨dc, dk⟩ := hasDerivAt_real_csc_linear_and_cot_linear e f t hst
    have du := (dc.const_mul b).const_add a
    have hlocal := eventually_signed_unit dk.continuousAt hk
    refine ⟨⟨hs, ⟨hn.mono fun _ h => Or.inl (by linarith), hn.mono fun _ h => Or.inl (by linarith)⟩,
      ⟨hn.mono fun _ h => by linarith, hn.mono fun _ h => by linarith⟩,
      hn.mono fun _ h => Or.inl ⟨⟨by linarith, (Real.sqrt_pos.2 (by linarith)).ne'⟩, (Real.sqrt_pos.2 (sub_pos.mpr h)).ne'⟩⟩,
      fun Φ hΦ => ⟨⟨⟨Or.inl hf, hbdef, hscale⟩, hs, (dk.continuousAt.eventually_ne hk).mono fun _ h => Or.inl h⟩, ?_⟩⟩
    simp only [one_div]
    have D := ((hΦ.comp t du).const_mul (-(a * f⁻¹ * (d * (1 / b)) ^ n * (k * |k|⁻¹))))
    refine (D.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [one_div] at hscale ⊢
      change -(a * f⁻¹ * (d * b⁻¹) ^ n * (k * |k|⁻¹)) *
          (u ^ m * (b * c) ^ n * (b * c * √u * √(u - 2 * a))⁻¹ * (b * (-(c * k) * f))) =
          u ^ m * (d * c) ^ n
      change 0 < a + b * c - a at hv
      change √u * √(u - 2 * a) = a * |k| at hroots
      have hbc : 0 < b * c := by linarith
      have hc : c ≠ 0 := (mul_ne_zero_iff.mp hbc.ne').2
      have hp : (d * c) ^ n = (d * b⁻¹) ^ n * (b * c) ^ n := by
        rw [← (RealRule.mul_rpow hscale (Or.inl hbc)).2]
        congr 1
        field_simp
      rw [show b * c * √u * √(u - 2 * a) = b * c * (a * |k|) by rw [← hroots]; ring, hp]
      have habs : |k| ≠ 0 := abs_ne_zero.mpr hk
      have hk2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
      field_simp [ha.ne', hf, hb, hc, habs]
      rw [hk2]
    · filter_upwards [hlocal] with x hx
      change Real.cot (e + f * x) * |Real.cot (e + f * x)|⁻¹ = k * |k|⁻¹ at hx
      simp only [one_div, Function.comp_apply, hx, neg_mul, mul_neg]
      rfl


/-- This chart includes the fractional-power integrand `(2 + 2 csc x)^(1/2) * (3 csc x)^(1/2)`. -/
private theorem exterior_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then 0 else if s = "x" then Real.pi / 6
      else if s = "a" ∨ s = "b" then 2 else if s = "d" then 3 else if s = "m" ∨ s = "n" then 1 / 2 else 1
    let r := rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionExteriorReal
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  read_exterior_csc
  norm_num [RealFunctions.csc, Real.sin_pi_div_six, RealPowerIsDefined]

end OSR.Rubi
