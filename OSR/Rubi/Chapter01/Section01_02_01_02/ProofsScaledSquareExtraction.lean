module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section
noncomputable section

/-! # Taking a scaled square through a quadratic power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The doubled quadratic order, not the unchanged monomial order, must support the new base. -/
def rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder : CalculusRule := { rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:4"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.heads : List HeadSemantics := rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.heads

theorem rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.conditions rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.body rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.result rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder] at hc hF ⊢
  slope_values [rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) hc.2.2.1 (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.heads rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.heads, rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.heads rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder.heads, rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_02Rule004XPowerTimesQuadraticPowerRewritingAtIntegralDoubledOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
