module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_02.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Tangent normalization with an integral tangent order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The sine product and the shift of the original cosine power need no slit tests. -/
def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder : CalculusRule :=
  { rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder"
    offCutComplex := []
    conditions := [.int (.var "m")] }

noncomputable def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder.heads rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder] at hc
  obtain ⟨j, hj⟩ := hc
  have near := hN.mono fun x hF => by
    slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder] at hF
    slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts] at hF
    let q := env "a" + env "b" * x
    let c := env "c"
    let d := env "d"
    let u := c * I.tan q
    let w := d * I.cos q
    let z := d * I.sin q
    have hu : P.powDefined u (env "m") := hF.1.2.2
    have hw : P.powDefined w (env "n") := hF.2
    have ht := right_ne_zero_of_mul (L.pow.ne_zero _ _ hu)
    have hd := left_ne_zero_of_mul (L.pow.ne_zero _ _ hw)
    have hcos := right_ne_zero_of_mul (L.pow.ne_zero _ _ hw)
    have hsin : I.sin q ≠ 0 := by
      intro h
      exact ht (by rw [L.fn.tan_eq, h, zero_mul])
    have hz := mul_ne_zero hd hsin
    have rel : u*w = c*z := by
      dsimp only [u, w, z]
      rw [L.fn.tan_eq]
      dsimp only [I] at *
      field_simp
    have eq : u ^ j * w ^ j = c ^ j * z ^ j := by rw [← mul_zpow, ← mul_zpow, rel]
    have dw := L.pow.int_defined w j (L.pow.ne_zero _ _ hw)
    have dz := L.pow.int_defined z j hz
    have h := L.pow_exponent_split (k := j) (e := env "n" + -1 * ↑j) rfl hw
    have ee : env "m" + -1 * env "n" = -(env "n" + -1 * ↑j) := by rw [hj]; ring
    have dm := L.pow_neg_defined h.1
    have en := L.pow_neg h.1
    rw [← ee] at dm en
    have fac : P.pow u ↑j * P.pow w ↑j * (P.pow z ↑j)⁻¹ = c ^ j := by
      rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, eq, mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero _ hz), mul_one]
    have val : c ^ j * P.pow z ↑j * P.pow w (env "n" + -1 * ↑j) = P.pow u ↑j * P.pow w (env "n") := by
      rw [L.pow.pow_int, L.pow.pow_int, ← eq, h.2]
      ring
    dsimp only [u, w, z, c, d, q, P, I] at dw dz dm en fac val
    exact And.intro hF (And.intro dw (And.intro dz (And.intro (L.pow_ne dz)
      (And.intro dm (And.intro (L.pow_ne dm) (And.intro en (And.intro fac val)))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder]
  slope_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, dw, dz, hz, dm, hm, en, fac, val⟩ := near.self_of_nhds
  simp only [← hj] at dw dz hz fac val
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (env "c" ^ j)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, h, _⟩ => by simpa only [hj] using h)
  · rw [fac, en, inv_inv, hj]
    rw [hj] at val
    linear_combination (I.ext.fn "u" [t]) * val

noncomputable def integralTanProductSample (s : String) : ℂ :=
  if s = "a" then (Real.pi : ℂ) / 4 else if s = "d" then -1 else 1

open Filter Topology in
theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder_instance :
    IntegralCutPointInstance rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex.head! integralTanProductSample 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder, rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]
  all_goals norm_num [integralTanProductSample, intValue?_eq_some_iff, -Filter.eventually_and]
  all_goals try exact ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    filter_upwards [reciprocal_trig_sample_near] with x ⟨_, hc, ht, _, _, _, _, _, _, _, _⟩
    repeat' apply And.intro
    all_goals first | exact hc | exact Or.inr ⟨ht, ⟨1, Int.cast_one.symm⟩⟩ |
      exact Or.inr ⟨hc, ⟨1, Int.cast_one.symm⟩⟩
  · rw [reciprocal_sample_sin]
    norm_num
    positivity

/-- The same source instance also lies on the old cosine cut. -/
theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder_cosine_instance :
    IntegralCutPointInstance rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.offCutComplex[1]! integralTanProductSample 0 := by
  obtain ⟨hc, hf, _⟩ := rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder_instance
  refine ⟨hc, hf, ?_⟩
  integral_cut_point_values [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingIntegralTanOrder, rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts]
  norm_num [integralTanProductSample]
  rw [reciprocal_sample_cos]
  norm_num
  positivity

end OSR.Rubi
