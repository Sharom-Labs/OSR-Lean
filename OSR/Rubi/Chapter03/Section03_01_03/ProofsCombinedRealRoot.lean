module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import OSR.Toolkit.BalancedAffineProduct
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LogarithmFactor

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Under the written balance, combine the real roots before any normalization by the intercepts. -/
def rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot : CalculusRule := { rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting with
  id := "integration.rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot"
  legacyId := none
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)]
  result := .var "I1"
  integrals := [("I1",
    .app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))
      (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "d1") (.var "d2"))
        (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]
  offCutComplex := [] }

def rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot.heads : List HeadSemantics := []

/-- The combined-root formula works on the whole regular real source, even when a written intercept vanishes. -/
theorem rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot_holds_real : rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot.HoldsForAllExponentsWithHeads rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot.heads], fun E _ => ?_⟩
  apply reductionHoldsForAllExponents_of_equal_integrands (by decide)
  intro env hc t hs
  have hb := hc _ (List.mem_cons_self ..)
  have hu : (env "d1" + env "e1" * t) * (env "d2" + env "e2" * t) =
      env "d1" * env "d2" + (env "e1" * env "e2") * t ^ 2 := by
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
    exact balanced_affine_product hb t
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot] at hs
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting] at hs
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot] at ⊢
  slope_values [rubi03_01_03Rule018LinearInLogOfXPowerOverTwoSqrtsOfLinearRewriting] at ⊢
  rw [(InterpretationLaws.realWithHeads E).pow.pow_two t]
  obtain ⟨hlog, ⟨h1, h2⟩, hd⟩ := hs
  have h3 := mul_nonneg h1.2 h2.2
  have hr := Real.sqrt_mul h1.2 (env "d2" + env "e2" * t)
  rw [hu] at h3 hr
  refine ⟨⟨hlog, ⟨.inl ⟨2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by norm_num), by norm_num⟩, ⟨intValue_two, h3⟩⟩, ?_⟩, ?_⟩
  · simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hr] using hd
  · simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hr]

end OSR.Rubi
