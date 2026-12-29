module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
import OSR.FractionalPower.WithExt
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # The written weighted residual on the stationary half-line of a homogeneous radical -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The weight restricts the source to the half-line where the logarithm is constant. -/
def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch : CalculusRule := { rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction with
  id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:19"
  offCutComplex := []
  conditions := [.eq (.var "a") (.int 0),
    .eq (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .nint (.var "m"),
    .gt (.int 0) (.app2 .mul (.app2 .mul (.var "e") (.var "f")) (.var "g"))] }

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch.heads : List HeadSemantics := []

private theorem constant_radical_branch {c e f g x : ℝ} (hc : 0 < c)
    (hbal : e ^ 2 = c * f ^ 2) (hsgn : e * f * g < 0) (hx : 0 < g * x) :
    f * √(c * x ^ 2) = -(e * x) := by
  have hx0 : x ≠ 0 := right_ne_zero_of_mul hx.ne'
  have hq : 0 < c * x ^ 2 := mul_pos hc (sq_pos_of_ne_zero hx0)
  have hp : (e * x) * (f * √(c * x ^ 2)) < 0 := by
    have hh : (e * f * g) * (g * x) < 0 := mul_neg_of_neg_of_pos hsgn hx
    have hh' : (e * f * x) * (g * g) < 0 := by convert hh using 1; ring
    have hneg := neg_of_mul_neg_left hh' (mul_self_nonneg g)
    convert mul_neg_of_neg_of_pos hneg (Real.sqrt_pos.2 hq) using 1; ring
  have hs : (f * √(c * x ^ 2)) ^ 2 = (e * x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le, mul_pow, hbal]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · rw [he] at hp
    exact False.elim ((mul_self_nonneg _).not_gt hp)
  · exact he

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch_holds_real : rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch.heads], fun E _ env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_two, K.pow_neg_one, intValue?_eq_some_iff, -eventually_and, -mul_inv_rev] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
  obtain ⟨rfl, hbal, hm, hsgn⟩ := hc
  simp only [zero_add, zero_mul, mul_zero, add_zero] at hF ⊢
  have hsgn : e * f * g < 0 := hsgn
  have hb : e ^ 2 = c * f ^ 2 := by linarith
  have hg : g ≠ 0 := right_ne_zero_of_mul hsgn.ne
  have he : e ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hsgn.ne)
  have hc : 0 < c := pos_of_mul_pos_left (hb ▸ sq_pos_of_ne_zero he) (sq_nonneg f)
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have hm' : ¬∃ j : ℤ, m = j := fun ⟨j, hj⟩ => hm j ((I.toInt?_eq _ _).2 hj)
  have hm1 : m + 1 ≠ 0 := fun h => hm' ⟨-1, by push_cast; linarith⟩
  have hp : ∀ᶠ x in 𝓝 t, 0 < g * x := hF.mono fun x hx => hx.1.resolve_right fun h => hm' h.2
  have hC : ∀ᶠ x in 𝓝 t, f * √(c * x ^ 2) = -(e * x) := hp.mono fun x => constant_radical_branch hc hb hsgn
  have hd : 0 < d := by
    have h := hF.self_of_nhds.2.2
    change 0 < d + e * t + f * √(c * t ^ 2) at h
    rw [hC.self_of_nhds] at h
    linarith
  have hsafe : ∀ᶠ x in 𝓝 t,
      P.powDefined (g*x) (m+1) ∧
      d * e * (c * x ^ 2) + f * (-1 * c * d * x) * √(c * x ^ 2) ≠ 0 := by
    filter_upwards [hp, hC] with x hx hC
    refine ⟨.inl hx, ?_⟩
    have hEq : d * e * (c * x ^ 2) + f * (-1 * c * d * x) * √(c * x ^ 2) = 2*d*e*c*x^2 := by
      linear_combination (-1 * c * d * x) * hC
    rw [hEq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd.ne') he) hc.ne')
      (pow_ne_zero _ (right_ne_zero_of_mul hx.ne'))
  refine ⟨?_, fun Φ _ => ⟨?_, ?_⟩⟩
  · filter_upwards [hF, hsafe] with x hx hs
    exact ⟨hs.1, hx.2.1, .inl (by simpa [show ∀ z : ℝ, (FieldInterpretation.real.withHeadInterpretation E).root z 2 = √z from fun _ => rfl] using hs.2)⟩
  · filter_upwards [hF, hsafe] with x hx hs
    exact ⟨⟨hs.1, hx.2⟩, .inl ⟨hg, hm1⟩⟩
  · have hT := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using hsafe.self_of_nhds.1)
    simp only [zero_add] at hT
    have hD := (hT.mul_const (Real.log d)).mul_const (g * (m + 1))⁻¹
    have hD' : HasDerivAt (fun x => P.pow (g * x) (m+1) * Real.log d * (g*(m+1))⁻¹)
        (P.pow (g*t) m * Real.log d) t := by
      have hshift := Real.rpow_add_one (hp.self_of_nhds.ne') m
      change (g*t) ^ (m+1) = (g*t) ^ m * (g*t) at hshift
      refine hD.congr_deriv ?_
      change ((m+1) * g * (g*t) ^ (m+1) / (g*t)) * Real.log d * (g*(m+1))⁻¹ = _
      rw [hshift]
      field_simp [hg, hm1, hp.self_of_nhds.ne', right_ne_zero_of_mul hp.self_of_nhds.ne', P, PowerExtension.realWithHeads]
      exact mul_comm _ _
    have hL : ∀ᶠ x in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).ln
        (d + e*x + f * (FieldInterpretation.real.withHeadInterpretation E).root (c*x^2) 2) = Real.log d :=
      hC.mono fun x hx => by change Real.log (d + e*x + f*√(c*x^2)) = _; rw [hx]; congr 1; ring
    refine (hD'.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hL.self_of_nhds]
    · filter_upwards [hL] with x hx
      simp [hx, P]

/-- The half-power weight selects positive x and removes the undefined moving half-line. -/
example :
    let env : String → ℝ := fun k => if k = "a" then 0 else if k = "d" then 2
      else if k = "e" then -1 else if k = "m" then 1/2 else 1
    let E : HeadInterpretation ℝ := .none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch.conditions ∧ TermIsDefined I P env rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch.body := by
  norm_num [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionOnConstantRadicalBranch, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, intValue?_eq_some_iff, Real.sqrt_one]
  intro j hj
  have h : (1 : ℤ) = 2 * j := by exact_mod_cast (show (1 : ℝ) = 2 * (j : ℝ) by linarith)
  omega

end OSR.Rubi
