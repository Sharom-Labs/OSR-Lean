module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules027To046
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.OppositeFactors
import OSR.Toolkit.RootQuotient

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md)

A rule whose result divides by the cotangent, away from the zeros of the cotangent. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
/-- RUBI 4.5.2.1 #29 away from `cot(e + f x) = 0`. -/
def rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero : CalculusRule := { rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting with
  id := rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting.id ++ "WhereCotNonzero"
  excluded := [.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))] }

/-- The heads `rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero` uses, with their registered meanings. -/
def rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero.heads : List HeadSemantics := []

/-- RUBI 4.5.2.1 #29 away from `cot(e + f x) = 0`, over ℝ: the factor is locally constant. -/
theorem rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero.heads rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero .real := by
  refine ⟨⟨by simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero.heads], by
    simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero.heads]⟩, fun E _ => ⟨fun env hcs t _ e he => ?_,
    reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers] at hcs he
    subst he
    have hf : env "f" ≠ 0 := hcs.2.2.2.2.2.1
    refine (sin_cos_isolated (env "e") hf t).mono fun v h => ?_
    simp only [DefinedWithPowers, evalWithPowers]
    exact ⟨⟨⟨trivial, trivial, trivial⟩, h.1⟩, cot_ne_zero h⟩
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy, ExcludedExpressionsNonzeroNear, assignmentWithIntegralValues,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, -, -, hf, -, -⟩ := hcs
  obtain ⟨⟨⟨hs, hA⟩, -, hB⟩, -, hc⟩ := hF
  refine ⟨hs, fun Φ hΦ => ⟨⟨⟨⟨hs, hA⟩, hs, hB⟩, hs, hc.mono fun v h => Or.inl h⟩, ?_⟩⟩
  have hs0 := hs.self_of_nhds
  have hc' : ∀ v, Real.cot (e + f * v) = Real.cos (e + f * v) * (Real.sin (e + f * v))⁻¹ :=
    fun v => by rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  have htan : ∀ v, Real.tan (e + f * v) =
      (Real.cos (e + f * v) * (Real.sin (e + f * v))⁻¹)⁻¹ := fun v => by
    rw [Real.tan_eq_sin_div_cos, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  simp only [hc', htan, RealFunctions.csc, one_div] at *
  have hr := eventually_div_eq_of_sq_eq_mul_sq (T := fun v => √(a + b * (Real.sin (e + f * v))⁻¹) *
    √(c + d * (Real.sin (e + f * v))⁻¹))
    (C := fun v => Real.cos (e + f * v) * (Real.sin (e + f * v))⁻¹) (M := -(a * c)) (t := t)
    (by fun_prop (disch := assumption)) hc.self_of_nhds (by
      filter_upwards [hA, hB, hs] with v hA hB hs
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB,
        linear_factors_mul_eq_one_sub_sq h1 h2 h3, mul_pow, Real.cos_sq']
      field_simp
      ring)
  refine ((hΦ.const_mul _).congr_of_eventuallyEq
    (hr.mono fun v h => congrArg (· * Φ "osrIntegral1" v) h)).congr_deriv ?_
  have h4 := hc.self_of_nhds
  rw [mul_assoc, inv_mul_cancel₀ h4, mul_one]

/-- Instance: `a = b = d = f = 1`, `c = -1`, `e = π/4`, and `x = 0`. -/
theorem rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero.heads rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨⟨by simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero.heads], by
    simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero.heads]⟩, fun E _ => ⟨fun env hcs t _ e he => ?_,
    reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    let L := InterpretationLaws.complexWithHeads E
    have hf : env "f" ≠ 0 := hcs.2.2.2.2.2.1
    refine ((L.fn.eventually_sin_linear_ne_zero (env "e") hf t).and
      (L.fn.eventually_cos_linear_ne_zero (env "e") hf t)).mono fun v hv => ?_
    simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,
      DefinedWithPowers, evalWithPowers, L.fn.cot_eq, hv.1, hv.2]
    exact hv.1
  let L := InterpretationLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingWhereCotNonzero, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting, rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingCopy,
    ExcludedExpressionsNonzeroNear, assignmentWithIntegralValues, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_two, K.pow_neg_one, L.fn.cot_eq, L.fn.csc_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, ha, _, hf, hc, _⟩ := hcs
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let S := fun v => I.sin (e + f * v)
  let C := fun v => I.cos (e + f * v)
  let A := fun v => a + b * (S v)⁻¹
  let B := fun v => c + d * (S v)⁻¹
  let T := fun v => I.root (A v) 2 * I.root (B v) 2
  let Q := fun v => C v * (S v)⁻¹
  have hs : ∀ᶠ v in 𝓝 t, S v ≠ 0 := hF.2.2.2
  have hz : ∀ᶠ v in 𝓝 t, C v ≠ 0 := hF.2.2.1
  have hq : ∀ᶠ v in 𝓝 t, Q v ≠ 0 := (hz.and hs).mono fun v hv => mul_ne_zero hv.1 (inv_ne_zero hv.2)
  have hab : ∀ᶠ v in 𝓝 t, A v * B v = -(a * c) * Q v ^ 2 := by
    have hx : b * c + a * d = 0 := (mul_eq_zero.1 (show (b * c + -(a * d)) * (b * c + a * d) = 0 by
      linear_combination -c ^ 2 * h2 + a ^ 2 * h3)).resolve_left h1
    have hy : b * d + a * c = 0 := (mul_eq_zero.1 (show d * (b * d + a * c) = 0 by
      linear_combination c * hx - b * h3)).resolve_left (by assumption)
    filter_upwards [hs] with v hv
    have he : (C v) ^ 2 = 1 - (S v) ^ 2 := by linear_combination L.fn.sq (e + f * v)
    dsimp [A, B, Q]
    rw [mul_pow, he]
    field_simp
    linear_combination S v * hx + hy
  have hn : A t * B t ≠ 0 := by
    rw [hab.self_of_nhds]
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero ha hc)) (pow_ne_zero _ hq.self_of_nhds)
  have hl := hasDerivAt_const_add_const_mul e f t
  have hS := (L.fn.sin _).comp t hl
  have hC := (L.fn.cos _).comp t hl
  have hQ : ContinuousAt Q t := hC.continuousAt.mul (hS.continuousAt.inv₀ hs.self_of_nhds)
  have hA := ((hS.inv hs.self_of_nhds).const_mul b).const_add a
  have hB := ((hS.inv hs.self_of_nhds).const_mul d).const_add c
  have hTA := (L.hasDerivAt_root_comp hA hF.1.1.2.self_of_nhds (left_ne_zero_of_mul hn)).1
  have hTB := (L.hasDerivAt_root_comp hB hF.1.2.2.self_of_nhds (right_ne_zero_of_mul hn)).1
  have hT : ContinuousAt T t := hTA.continuousAt.mul hTB.continuousAt
  have hconstant := eventually_const_of_sq (κ := fun v => T v * (Q v)⁻¹)
    (hT.mul (hQ.inv₀ hq.self_of_nhds)) (neg_ne_zero.2 (mul_ne_zero ha hc)) (by
      filter_upwards [hab, hq, hF.1.1.2, hF.1.2.2] with v hv hqv hAv hBv
      change (T v * (Q v)⁻¹) ^ 2 = -(a * c)
      rw [mul_pow, show (T v) ^ 2 = A v * B v by rw [show T v = _ from rfl, mul_pow, L.root_sq _ hAv, L.root_sq _ hBv], hv]
      field_simp)
  refine ⟨hF.2.1, fun Φ hΦ => ⟨⟨hF.1, hF.2.1, (hz.and hs).mono fun v hv => .inl hv⟩, ?_⟩⟩
  have hDeriv := hΦ.const_mul (T t * (Q t)⁻¹)
  refine (hDeriv.congr_of_eventuallyEq (hconstant.mono fun v hv => ?_)).congr_deriv ?_
  · change T v * (S v * (C v)⁻¹) * Φ "osrIntegral1" v = _
    rw [show S v * (C v)⁻¹ = (Q v)⁻¹ by simp [Q, mul_inv_rev]]
    rw [hv]
  · change T t * (Q t)⁻¹ * Q t = T t
    rw [mul_assoc, inv_mul_cancel₀ hq.self_of_nhds, mul_one]


end

end OSR.Rubi
