module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # The signed square-root coordinate for real quadratic radicals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private noncomputable def signedRoot (x : ℝ) : ℝ := x * (√|x|)⁻¹

private theorem abs_signed_root {x : ℝ} (hx : x ≠ 0) : |signedRoot x| = √|x| := by
  have h := Real.sqrt_pos.2 (abs_pos.2 hx)
  rw [signedRoot, abs_mul, abs_inv, abs_of_pos h]
  calc
    |x| * (√|x|)⁻¹ = (√|x|)^2 * (√|x|)⁻¹ := by rw [Real.sq_sqrt (abs_nonneg x)]
    _ = √|x| := by rw [pow_two, mul_inv_cancel_right₀ h.ne']

private theorem signed_root_mul_abs {x : ℝ} (hx : x ≠ 0) : signedRoot x * |signedRoot x| = x := by
  rw [abs_signed_root hx, signedRoot, inv_mul_cancel_right₀ (Real.sqrt_pos.2 (abs_pos.2 hx)).ne']

private theorem has_strict_deriv_at_signed_root {x : ℝ} (hx : x ≠ 0) :
    HasStrictDerivAt signedRoot (2⁻¹ * (√|x|)⁻¹) x := by
  have hpos {z : ℝ} (h : 0 < z) : signedRoot z = √z := by
    change z * (√|z|)⁻¹ = √z
    rw [abs_of_pos h]
    calc
      z * (√z)⁻¹ = (√z)^2 * (√z)⁻¹ := by rw [Real.sq_sqrt h.le]
      _ = √z := by rw [pow_two, mul_inv_cancel_right₀ (Real.sqrt_pos.2 h).ne']
  have hneg {z : ℝ} (h : z < 0) : signedRoot z = -√(-z) := by
    have hh : 0 < -z := neg_pos.2 h
    change z * (√|z|)⁻¹ = -√(-z)
    rw [abs_of_neg h]
    calc
      z * (√(-z))⁻¹ = -((√(-z))^2) * (√(-z))⁻¹ := by rw [Real.sq_sqrt hh.le, neg_neg]
      _ = -√(-z) := by rw [neg_mul, pow_two, mul_inv_cancel_right₀ (Real.sqrt_pos.2 hh).ne']
  obtain hn | hp := lt_or_gt_of_ne hx
  · have hd := (((hasStrictDerivAt_id x).neg).sqrt (neg_ne_zero.2 hx)).neg
    rw [abs_of_neg hn]
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id_eq, neg_neg, neg_mul, mul_neg, div_eq_mul_inv, mul_inv_rev, one_mul, Pi.neg_apply, id_eq, mul_comm]
    · exact (gt_mem_nhds hn).mono fun z hz => (hneg hz).symm
  · have hd := (hasStrictDerivAt_id x).sqrt hx
    rw [abs_of_pos hp]
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id_eq, one_div, div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm]
    · exact (lt_mem_nhds hp).mono fun z hz => (hpos hz).symm

/-- In the signed coordinate `y = x/√|x|`, the inverse is `x = y|y|`. Neither half-line is cut away. -/
def rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot : CalculusRule := { rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution with
  id := "integration.rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:89"
  substs := [("I1", .app2 .mul (.var "x") (.pow (.app2 .root (.app1 .abs (.var "x")) (.int 2)) (.int (-1))))]
  integrals := let y := .var "x"; let Y := .app2 .mul y (.app1 .abs y)
    [("I1", .app2 .mul (.app2 .mul (.pow Y (.var "m")) (.app1 .abs y))
      (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") Y))
        (.app2 .mul (.var "c") (.pow Y (.int 2)))) (.int 2)) (.int (-1))))]
  conditions := [] }

def rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot.heads
      rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers,
    rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot,
    rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution]
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env _ t hF => ?_
  read_rule at hF ⊢
  refine ⟨2, fun x => 2⁻¹ * (√|x|)⁻¹, ?_⟩
  filter_upwards [hF] with x ⟨hx, hQ, hQ0⟩
  have x0 := L.pow.ne_zero _ _ hx
  have hs : √|x| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 x0)).ne'
  have hA : I.fn .abs = abs := rfl
  have hAd (x : ℝ) : I.fnDefined .abs x := trivial
  have hD : I.rootDefined |x| 2 := ((SquareRootLaws.real E).pos _ (abs_pos.2 x0)).1
  have hy : x * (I.root |x| 2)⁻¹ = signedRoot x := rfl
  have hR : I.root |x| 2 = √|x| := rfl
  dsimp only [I] at hA hAd hD hy hR
  simp only [hA, hAd, hy, hD]
  simp only [signed_root_mul_abs x0]
  simp only [hR, hs, true_and, and_true, not_false_eq_true,
    abs_signed_root x0, hx, hQ, hQ0]
  refine ⟨⟨?_, mul_ne_zero (by norm_num) (inv_ne_zero hs)⟩, ?_⟩
  · exact has_strict_deriv_at_signed_root x0
  · field_simp

example :
    let env : String → ℝ := fun k => if k = "x" then -2 else if k = "m" then 2 else if k = "a" then 1 else 0
    DefinedWithPowers .real .real env rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot.body := by
  norm_num [rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitutionSignedRoot, rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Real.rpow_natCast]
  exact ⟨2, by norm_num⟩


end OSR.Rubi
