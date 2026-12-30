module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedConstantFactor
import OSR.Toolkit.BalancedAffineProduct
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LogarithmFactor
import OSR.Toolkit.PowerIdentities

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Combine the powers before any normalization by the constant term. -/
def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower : CalculusRule :=
  { rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower"
    legacyId := none
    conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)]
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.pow (.var "x") (.var "m"))
        (.pow (.app2 .add (.app2 .mul (.var "d1") (.var "d2"))
          (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.var "x") (.int 2)))) (.var "q")))
      (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))]
    offCutComplex := [] }

def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower.heads : List HeadSemantics := []

/-- The rewritten integrand works at every real order on the source, including half-integer orders at negative intercept scale. -/
theorem rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower_holds_real : rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower.HoldsForAllExponentsWithHeads rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower.heads], fun E _ => ?_⟩
  apply reductionHoldsForAllExponents_of_equal_integrands (by decide)
  intro env hc t hs
  have hb := hc _ (List.mem_cons_self ..)
  have hu : (env "d1" + env "e1" * t) * (env "d2" + env "e2" * t) =
      env "d1" * env "d2" + env "e1" * env "e2" * t ^ 2 := by
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
    exact balanced_affine_product hb t
  slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower] at hs
  slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting] at hs
  slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingWithCombinedRealPower] at ⊢
  slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting] at ⊢
  rw [(InterpretationLaws.realWithHeads E).pow.pow_two t, ← hu]
  obtain ⟨⟨⟨hm, h1⟩, h2⟩, hlog⟩ := hs
  have hd := powDefined_mul_real h1 h2
  have he : ((env "d1" + env "e1" * t) * (env "d2" + env "e2" * t)) ^ (env "q") =
      (env "d1" + env "e1" * t) ^ (env "q") * (env "d2" + env "e2" * t) ^ (env "q") := by
    rcases h1 with h1 | ⟨_, j, hj⟩
    · rcases h2 with h2 | ⟨_, j, hj⟩
      · exact Real.mul_rpow h1.le h2.le
      · simp only [hj, Real.rpow_intCast, mul_zpow]
    · simp only [hj, Real.rpow_intCast, mul_zpow]
  refine ⟨⟨⟨hm, ⟨.inl ⟨2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by norm_num), by norm_num⟩, hd⟩⟩, hlog⟩, ?_⟩
  change (_ * (_ ^ (env "q"))) * _ = (_ * (_ ^ (env "q")) * (_ ^ (env "q"))) * _
  simp only [he, mul_assoc]

end OSR.Rubi
