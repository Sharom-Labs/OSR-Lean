module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules021To081
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Complex arccoth split orders when scaling introduces no principal argument wrap -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem complexWithHeads_pow_value (E : HeadInterpretation ℂ) (u p : ℂ) :
    (PowerExtension.complexWithHeads E).pow u p = u ^ p := rfl

/-- A positive real scale introduces no phase, while an integer split order is insensitive to wraps. -/
private theorem complex_normalized_defined_split {E : HeadInterpretation ℂ} {u v c p k : ℂ}
    (he : u = c * v) (hv : v ∈ Complex.slitPlane) (hU : (PowerExtension.complexWithHeads E).powDefined u p)
    (hk : (∃ j : ℤ, k = j) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 c) :
    (PowerExtension.complexWithHeads E).powDefined c k ∧
      (PowerExtension.complexWithHeads E).powDefined u (p + -1 * k) ∧
      c ^ k * u ^ (p + -1 * k) * (v ^ (p + -1 * k))⁻¹ * v ^ p = u ^ p := by
  let L := InterpretationLaws.complexWithHeads E
  have v0 := Complex.slitPlane_ne_zero hv
  have u0 := L.pow.ne_zero _ _ hU
  have c0 : c ≠ 0 := fun hc => u0 (by rw [he, hc, zero_mul])
  rcases hk with ⟨j, rfl⟩ | hk
  · have hu : (PowerExtension.complexWithHeads E).powDefined u (p + -1 * (j : ℂ)) := by
      rw [neg_one_mul, ← Int.cast_neg]; exact L.pow.shift_defined _ _ _ hU
    refine ⟨L.pow.int_defined _ _ c0, hu, ?_⟩
    simp only [neg_one_mul, Complex.cpow_add _ _ u0, Complex.cpow_add _ _ v0,
      Complex.cpow_neg, Complex.cpow_intCast]
    have ej : u ^ j = c ^ j * v ^ j := by rw [he, mul_zpow]
    rw [ej]
    field_simp [Complex.cpow_ne_zero_iff.2 (.inl v0), zpow_ne_zero j c0, zpow_ne_zero j v0]
  · obtain ⟨_, hi, hr⟩ := hk
    simp only [Complex.zero_re, Complex.zero_im] at hi hr
    have hce : c = (c.re : ℂ) := Complex.ext rfl (by simpa using hi)
    have hd : c ∈ Complex.slitPlane := hce ▸ Complex.ofReal_mem_slitPlane.2 hr
    have hz : u ∈ Complex.slitPlane := by
      rw [he, hce, Complex.mem_slitPlane_iff] at *
      rw [Complex.mul_re, Complex.mul_im]
      simpa [Complex.ofReal_re, Complex.ofReal_im, hr.ne', mul_pos_iff_of_pos_left hr] using hv
    have em : ∀ z : ℂ, u ^ z = c ^ z * v ^ z := by
      intro z
      rw [Complex.cpow_def_of_ne_zero u0, Complex.cpow_def_of_ne_zero c0, Complex.cpow_def_of_ne_zero v0,
        ← Complex.exp_add, he, hce, mul_comm (c.re : ℂ) v, Complex.log_mul_ofReal _ hr _ v0, Complex.ofReal_log hr.le]
      rw [add_mul]
    refine ⟨.inl hd, .inl hz, ?_⟩
    rw [em, ← mul_assoc, mul_inv_cancel_right₀ (Complex.cpow_ne_zero_iff.2 (.inl v0)),
      ← Complex.cpow_add _ _ c0, show k + (p + -1*k) = p by ring, em]

private def normalizedExteriorBase : Expr := .app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1))
  (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))

/-- Leave the cut of the normalized base out, and allow a defined split for a positive real scale. -/
def rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart : CalculusRule := { rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting with
  id := "integration.rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:75"
  conditions := [.eq (.fn "k" (.args [.var "p"])) (.fn "k" (.args [.var "p"])),
    .or (.int (.fn "k" (.args [.var "p"]))) (.gt (.var "c") (.int 0)),
    .eq (.app2 .add (.var "c") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)] }

def rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart.heads : List HeadSemantics := []

theorem rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart.heads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart.heads], fun E _ => ⟨?_, ?_⟩⟩
  · change BranchCutsAreThin _ _ "x" _ _ [normalizedExteriorBase]
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env _ t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    let L := InterpretationLaws.complexWithHeads E
    have hden : ∀ᶠ y in 𝓝 t, env "a" * y ≠ 0 := hF.mono fun y hy => by
      simp only [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart] at hy
      have hy := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hy
      slope_values [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting] at hy
      exact hy.2.1
    have a0 := left_ne_zero_of_mul hden.self_of_nhds
    refine ⟨hden.mono (fun y hy => ?_), ?_⟩
    · slope_values [normalizedExteriorBase]
      have hz := mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 (right_ne_zero_of_mul hy))
      have hR := L.pow.int_defined _ (-1 : ℤ) hz
      rw [L.pow.pow_two, L.pow.pow_two]
      exact ⟨⟨Or.inr (L.pow.int_defined _ (2 : ℤ) a0),
        Or.inr (L.pow.int_defined _ (2 : ℤ) (right_ne_zero_of_mul hy))⟩, Or.inr (by simpa only [Int.cast_neg, Int.cast_one] using hR)⟩
    · refine ⟨fun y => -(2 * env "a" ^ 2 * y) / (env "a" ^ 2 * y ^ 2) ^ 2 * (-1), ?_⟩
      filter_upwards [nhdsWithin_le_nhds hden] with y hy
      have y0 := right_ne_zero_of_mul hy
      have z0 := mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 y0)
      have hD : HasDerivAt (fun z : ℂ => env "a" ^ 2 * z ^ 2) (2 * env "a" ^ 2 * y) y := by
        convert ((hasDerivAt_id y).pow 2).const_mul (env "a" ^ 2) using 1 <;> simp <;> ring
      constructor
      · convert ((hD.inv z0).mul_const (-1)).const_add 1 using 1
        ext z
        simp [normalizedExteriorBase, evalWithPowers, L.pow.pow_two, L.pow.pow_neg_one, mul_comm]
      · exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 a0)) y0)) (pow_ne_zero 2 z0)) (by norm_num)
  · change ReductionHoldsForAllExponents _ _ "x" _ (undefinedOnBranchCutsOf _ [normalizedExteriorBase]) _ _
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let L := InterpretationLaws.complexWithHeads E
    refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
    have hF := hN.self_of_nhds
    have hF' := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF
    obtain ⟨hF, hcut⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF'
    have hv := (hcut normalizedExteriorBase (by simp)).2
    have hv' : (1 + -1 * (env "a"^2 * x^2)⁻¹) ∈ Complex.slitPlane := by
      simpa [normalizedExteriorBase, evalWithPowers, L.pow.pow_two, L.pow.pow_neg_one] using hv
    have hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF
    have hValue (Q : Expr) : exprValue I P (Function.update env "x" x) (undefinedOnBranchCutsOf Q [normalizedExteriorBase]) =
        exprValue I P (Function.update env "x" x) Q :=
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.symm.trans
        ((evalWithPowers_undefinedOnBranchCutsOf ..).trans (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    rw [hValue]
    simp only [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingOnNormalizedComplexChart] at hc hF ⊢
    slope_values [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting] at hc hF ⊢
    have hK := hc.1
    have hSplit := hc.2.1
    have hbalance := hc.2.2.1
    slope_values [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting] at hK hSplit hbalance
    let k := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]
    have hk : (∃ j : ℤ, k = j) ∨ I.lt 0 (env "c") := hSplit.imp And.right id
    have hU : P.powDefined (env "c" + env "d" * (x^2)⁻¹) (env "p") := hF.1.2.2
    have a0 : env "a" ≠ 0 := left_ne_zero_of_mul hF.2.1
    have x0 : x ≠ 0 := right_ne_zero_of_mul hF.2.1
    have he : env "c" + env "d" * (x^2)⁻¹ = env "c" * (1 + -1 * (env "a"^2 * x^2)⁻¹) := by
      field_simp
      linear_combination hbalance
    have u0 := L.pow.ne_zero _ _ hU
    have c0 : env "c" ≠ 0 := fun h => u0 (by rw [he, h, zero_mul])
    have d0 : env "d" ≠ 0 := fun hd => c0 (by simpa [hd] using hbalance)
    obtain ⟨hC, hU', H⟩ := complex_normalized_defined_split (E := E) he hv' hU hk
    have hV : P.powDefined (1 + -1 * (env "a"^2 * x^2)⁻¹) (env "p") := .inl hv'
    have hV' : P.powDefined (1 + -1 * (env "a"^2 * x^2)⁻¹) (env "p" + -1*k) := .inl hv'
    dsimp [k] at hC hU' hV' H
    refine ⟨by grind, by grind, ?_, ?_⟩
    · have hd : -2 * env "d" * x * (x ^ 2) ^ (-2 : ℤ) =
          env "c" * (2 * env "a"^2 * x * (env "a"^2 * x^2)^(-2 : ℤ)) := by
        rw [zpow_neg, zpow_neg]
        field_simp
        linear_combination -hbalance
      have D := logarithmic_derivative_eq_of_proportional u0 (Complex.slitPlane_ne_zero hv') he hd
      linear_combination (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) * D
    · simp only [P, complexWithHeads_pow_value]
      linear_combination ((I.ext.fn "u" [x]) * I.exp (env "n" * I.fn .arctanh (env "a" * x)⁻¹)) * H

end OSR.Rubi
