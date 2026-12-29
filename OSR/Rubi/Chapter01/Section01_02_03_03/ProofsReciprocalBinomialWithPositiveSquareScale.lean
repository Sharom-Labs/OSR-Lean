module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
import OSR.Toolkit.AssumedExpansions
import OSR.Toolkit.ReciprocalTrinomial

@[expose] public section
noncomputable section

/-! Normalize the reciprocal binomial without requiring a split order. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "Y" => Expr.pow (Expr.var "x") (Expr.var "n")
local notation "S" => Expr.pow Y (Expr.int 2)

/-- Retain a positive square as a separate scale on both real components. -/
def rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithPositiveSquareScale : CalculusRule := { rubi01_02_03_03Rule056TwoBinomialPowersRewriting with
  id := "integration.rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithPositiveSquareScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:46"
  result := .var "I1"
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") Y)) (.var "q"))
    (.app2 .mul (.pow S (.app2 .mul (.int (-1)) (.var "p")))
      (.pow (.app2 .add (.var "c") (.app2 .mul (.var "a") S)) (.var "p"))))]
  offCutComplex := []
  conditions := [.eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n"))] }

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithPositiveSquareScale_holds_real :
    rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithPositiveSquareScale.HoldsForAllExponents .real := by
  refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hF => ?_
  have hn : env "mn2" = -2 * env "n" := by
    simpa [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithPositiveSquareScale, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
  filter_upwards [hF] with x h
  simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithPositiveSquareScale, rubi01_02_03_03Rule056TwoBinomialPowersRewriting, DefinedWithPowers, evalWithPowers, PowerExtension.real] at h
  have hxy := ((InterpretationLaws.realWithHeads HeadInterpretation.none).alg.mul_int x (env "n") (-2) h.1.1).2
  change x ^ (env "n" * ((-2 : ℤ) : ℝ)) = (x ^ env "n") ^ (-2 : ℤ) at hxy
  have hs : x ^ env "mn2" = ((x ^ env "n")⁻¹)^2 := by
    rw [hn, mul_comm, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, hxy, zpow_neg, zpow_ofNat, inv_pow]
  rw [hs] at h
  have hy := PowerAlgebraLaws.real.ne_zero x (env "n") h.1.1
  have hb := real_reciprocal_trinomial_at (a := env "a") (b := 0) (c := env "c") (p := env "p") hy (by simpa [PowerExtension.real] using h.2.2)
  simp [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithPositiveSquareScale, rubi01_02_03_03Rule056TwoBinomialPowersRewriting, DefinedWithPowers, evalWithPowers, PowerExtension.real, hs, h.1]
  refine ⟨⟨.inl (sq_pos_of_ne_zero hy), by simpa [PowerExtension.real] using hb.1⟩, .inl ?_⟩
  simpa [PowerExtension.real] using hb.2

end OSR.Rubi
