module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The written tests are just the exponent selector. -/
def rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted : CalculusRule :=
  { rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting with
    id := "integration.rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted"
    conditions := rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting.conditions.take 2 }

private noncomputable def negativeTangentSample (s : String) : ℝ :=
  if s = "e" then -(Real.pi / 4) else if s = "a" then -1 else if s = "m" then 1 / 2
  else if s = "n" then -(1 / 2) else 1

private theorem negativeTangentSample_local : ∀ᶠ x in 𝓝 (0 : ℝ),
    Real.sin (-(Real.pi / 4) + x) < 0 ∧ 0 < Real.cos (-(Real.pi / 4) + x) := by
  have hs : Continuous fun x : ℝ => Real.sin (-(Real.pi / 4) + x) := by fun_prop
  have hc : Continuous fun x : ℝ => Real.cos (-(Real.pi / 4) + x) := by fun_prop
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  exact (hs.continuousAt.eventually (gt_mem_nhds (by simp [Real.sin_pi_div_four, hp]))).and
    (hc.continuousAt.eventually (lt_mem_nhds (by simp [Real.cos_pi_div_four, hp])))

private theorem neg_half_not_integer : ¬ ∃ k : ℤ, -(1 / 2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have he : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
  exact (show (2 * k : ℤ) ≠ -1 by omega) (by exact_mod_cast he)

set_option linter.unusedSimpArgs false in
/-- Both source bases are positive near `-π/4`, but the unscaled tangent is negative. -/
theorem rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted_not_holds_real : ¬ rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted) rfl negativeTangentSample 0 ?_ ?_ _ List.mem_cons_self ?_ h
  · norm_num [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, negativeTangentSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, intValue?_eq_some_iff, neg_half_not_integer]
  · filter_upwards [negativeTangentSample_local] with x hx
    have hs : 0 < -(Real.sin (-(Real.pi / 4) + x))⁻¹ := by exact neg_pos.mpr (inv_lt_zero.mpr hx.1)
    have hc : 0 < (Real.cos (-(Real.pi / 4) + x))⁻¹ := inv_pos.mpr hx.2
    norm_num [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, negativeTangentSample, DefinedWithPowers, evalWithPowers,
      Function.update, FieldInterpretation.real, PowerExtension.real, RealFunctions.sec, RealFunctions.csc, hx.1.ne, hx.2.ne', hs, hc]
  · norm_num [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, negativeTangentSample, DefinedWithPowers, evalWithPowers,
      Function.update, FieldInterpretation.real, PowerExtension.real, Real.tan_pi_div_four, neg_half_not_integer]

def scaledTangentPower : Expr :=
  .pow (.app2 .mul (.app2 .div (.var "b") (.var "a"))
    (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")

/-- With opposite orders, combine the two source powers into one scaled tangent power. -/
def rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent : CalculusRule :=
  { rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted with
    id := "integration.rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent"
    result := .var "I1"
    integrals := [("I1", scaledTangentPower)] }

set_option linter.unusedSimpArgs false in
theorem rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent_holds_real : rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent.HoldsForAllExponents .real := by
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" _ _ _ _
  intro env hc t hF
  norm_num [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, intValue?_eq_some_iff] at hc
  obtain ⟨hn, hm⟩ := hc
  have hm' : env "m" = -env "n" := by linarith
  let θ := fun x : ℝ => env "e" + env "f" * x
  let U := fun x : ℝ => env "a" * (Real.sin (θ x))⁻¹
  let V := fun x : ℝ => env "b" * (Real.cos (θ x))⁻¹
  have hs : ∀ᶠ x in 𝓝 t, Real.sin (θ x) ≠ 0 ∧ 0 < U x ∧ Real.cos (θ x) ≠ 0 ∧ 0 < V x := by
    filter_upwards [hF] with x hx
    norm_num [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, DefinedWithPowers, evalWithPowers,
      Function.update, FieldInterpretation.real, PowerExtension.real, RealFunctions.sec, RealFunctions.csc, hm', θ, U, V] at hx ⊢
    rcases hx with ⟨⟨hs, hu⟩, hc, hv⟩
    exact ⟨hs, hu.elim id (fun ⟨_, k, hk⟩ => (hn (-k) (by simpa using congrArg Neg.neg hk)).elim),
      hc, hv.elim id (fun ⟨_, k, hk⟩ => (hn k hk).elim)⟩
  have hmul (x : ℝ) (hsx : Real.sin (θ x) ≠ 0) (hux : 0 < U x) (hcx : Real.cos (θ x) ≠ 0) (hvx : 0 < V x) :
      0 < env "b" / env "a" * Real.tan (θ x) ∧
      (env "b" / env "a" * Real.tan (θ x)) ^ env "n" = (U x) ^ env "m" * (V x) ^ env "n" := by
    have ha : env "a" ≠ 0 := by intro ha; simp [U, ha] at hux
    have he : env "b" / env "a" * Real.tan (θ x) = (U x)⁻¹ * V x := by
      simp [U, V, Real.tan_eq_sin_div_cos]
      field_simp
    rw [he]
    refine ⟨mul_pos (inv_pos.mpr hux) hvx, ?_⟩
    rw [Real.mul_rpow (inv_nonneg.mpr hux.le) hvx.le, Real.inv_rpow hux.le, hm', Real.rpow_neg hux.le]
  constructor
  · intro i hi
    simp only [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent, List.mem_singleton] at hi
    subst i
    filter_upwards [hs] with x hx
    have hp := (hmul x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).1
    have ha : env "a" ≠ 0 := by intro ha; simp [U, ha] at hx
    norm_num [scaledTangentPower, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real, θ, hx.2.2.1, hp, ha]
  · intro Φ hΦ
    have hd := hΦ ("I1", scaledTangentPower) List.mem_cons_self
    have hx := hs.self_of_nhds
    have he := (hmul t hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).2
    dsimp [θ, U, V] at he
    refine ⟨.of_forall fun _ => trivial, ?_⟩
    simp [scaledTangentPower, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real] at hd
    rw [he] at hd
    simpa [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real, RealFunctions.sec, RealFunctions.csc, assignmentWithIntegralValues] using hd

set_option linter.unusedSimpArgs false in
/-- The scaled tangent chart applies throughout the literal real source domain. -/
theorem rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted_covered_by_variants_real :
    rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted.CoveredByVariants [] [rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · refine ⟨.none, negativeTangentSample, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.real, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, negativeTangentSample,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        intValue?_eq_some_iff, neg_half_not_integer]
    · filter_upwards [negativeTangentSample_local] with x hx
      have hs : 0 < -(Real.sin (-(Real.pi / 4) + x))⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hx.1)
      have hc : 0 < (Real.cos (-(Real.pi / 4) + x))⁻¹ := inv_pos.mpr hx.2
      norm_num [CoverageReading.real, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingAsPrinted, rubi04_01_00_03Rule011CscPowerTimesSecPowerRewriting, negativeTangentSample,
        DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, PowerExtension.real, RealFunctions.sec, RealFunctions.csc, hx.1.ne, hx.2.ne', hs, hc]
  · intro E _ env t h
    exact ⟨rubi04_01_00_03Rule011CscPowerTimesSecPowerRewritingWithScaledTangent, List.mem_singleton_self _, h⟩

end OSR.Rubi
