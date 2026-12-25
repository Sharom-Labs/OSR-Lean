module

public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules027To046
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.OppositeFactors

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

end

end OSR.Rubi
