module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules015To021WithPowersOfSinAndLinearInSin
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.OppositeFactors

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md)

A rule whose result divides by the cosine, away from the zeros of the cosine. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 4.1.2.3 #21 away from `cos(e + f x) = 0`. -/
def rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero : CalculusRule := { rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting with
  id := rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.id ++ "WhereCosNonzero"
  excluded := [.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))] }

/-- The heads `rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero` uses, with their registered meanings. -/
def rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero.heads : List HeadSemantics := []

/-- RUBI 4.1.2.3 #21 away from `cos(e + f x) = 0`, over ℝ: the factor is locally constant. -/
theorem rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero.heads rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero .real := by
  refine ⟨⟨by simp [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero.heads], by
    simp [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero.heads]⟩, fun E _ => ⟨fun env hcs t _ e he => ?_,
    reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero, rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting, rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingWhereCosNonzero, rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting, rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy, ExcludedExpressionsNonzeroNear, assignmentWithIntegralValues,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, -, -, hf, -, -⟩ := hcs
  obtain ⟨⟨⟨hA, hB⟩, hs⟩, hc⟩ := hF
  have hs' : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 :=
    hs.mono fun v h => h.elim id (K.ne_zero _ _)
  refine ⟨hs', fun Φ hΦ => ⟨⟨⟨hA, hB⟩, hc.mono fun v h => Or.inl h⟩, ?_⟩⟩
  have hr := eventually_div_eq_of_sq_eq_mul_sq (T := fun v => √(a + b * Real.sin (e + f * v)) *
    √(c + d * Real.sin (e + f * v))) (C := fun v => Real.cos (e + f * v)) (M := a * c) (t := t)
    (by fun_prop) hc.self_of_nhds (by
      filter_upwards [hA, hB] with v hA hB
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, linear_factors_mul_eq_one_sub_sq h1 h2 h3, Real.cos_sq'])
  refine ((hΦ.const_mul _).congr_of_eventuallyEq
    (hr.mono fun v h => congrArg (· * Φ "osrIntegral1" v) h)).congr_deriv ?_
  have h4 := hc.self_of_nhds
  have h5 := hs'.self_of_nhds
  rw [Real.cot_eq_cos_div_sin]
  field_simp

end

end OSR.Rubi
