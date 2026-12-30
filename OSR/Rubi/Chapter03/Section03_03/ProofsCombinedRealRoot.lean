module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
import OSR.Toolkit.BalancedAffineProduct
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LogarithmFactor

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Under the written balance, combine the real roots before any normalization by the intercepts. -/
def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot : CalculusRule := { rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting with
  id := "integration.rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot"
  legacyId := none
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f2") (.var "g1")) (.app2 .mul (.var "f1") (.var "g2"))) (.int 0)]
  result := .var "I1"
  integrals := [("I1",
    .app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "f1") (.var "f2"))
        (.app2 .mul (.app2 .mul (.var "g1") (.var "g2")) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]
  offCutComplex := [] }

def rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot.heads : List HeadSemantics := []

/-- The combined-root formula works on the whole regular real source, even when a written intercept vanishes. -/
theorem rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot_holds_real : rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot.HoldsForAllExponentsWithHeads rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot.heads], fun E _ => ?_⟩
  apply reductionHoldsForAllExponents_of_equal_integrands (by decide)
  intro env hc t hs
  have hb := hc _ (List.mem_cons_self ..)
  have hu : (env "f1" + env "g1" * t) * (env "f2" + env "g2" * t) =
      env "f1" * env "f2" + (env "g1" * env "g2") * t ^ 2 := by
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
    exact balanced_affine_product hb t
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot] at hs
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting] at hs
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewritingWithCombinedRealRoot] at ⊢
  slope_values [rubi03_03Rule019LinearInLogOfLinearPowerOverTwoSqrtsOfLinearRewriting] at ⊢
  rw [(InterpretationLaws.realWithHeads E).pow.pow_two t]
  obtain ⟨hlog, ⟨h1, h2⟩, hd⟩ := hs
  have h3 := mul_nonneg h1.2 h2.2
  have hr := Real.sqrt_mul h1.2 (env "f2" + env "g2" * t)
  rw [hu] at h3 hr
  refine ⟨⟨hlog, ⟨.inl ⟨2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by norm_num), by norm_num⟩, ⟨intValue_two, h3⟩⟩, ?_⟩, ?_⟩
  · simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hr] using hd
  · simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hr]

end OSR.Rubi
