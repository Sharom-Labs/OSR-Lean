module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral order the linear and quadratic powers multiply to the cubic power, with no cut. -/
def rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewritingAtIntegralProductOrder : CalculusRule :=
  { rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewritingAtIntegralProductOrder"
    conditions := .int (.var "p") :: rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting.conditions
    result := .app2 .mul (.int 1) (.var "I1")
    offCutComplex := [] }

def rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewritingAtIntegralProductOrder.heads : List HeadSemantics := []

theorem rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewritingAtIntegralProductOrder_holds_complex :
    rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewritingAtIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewritingAtIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by trivial, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ (by intros; rfl)
  intro env hc t hF
  slope_values [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewritingAtIntegralProductOrder] at hc hF ⊢
  slope_values [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined]
  slope_values [rubi01_02_01_03Rule030TwoLinearPowersTimesQuadraticPowerRewriting]

  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p at *
  obtain ⟨⟨j, hj⟩, q1, q2, hm, -⟩ := hc
  subst m
  obtain ⟨⟨h1, hW⟩, h2⟩ := hF
  have e0 : a * d + c * e * t ^ 3 = (d + e * t) * (a + b * t + c * t ^ 2) := by
    linear_combination -t * q1 - t ^ 2 * q2
  have h0 := mul_ne_zero (L.pow.ne_zero _ _ h1) (L.pow.ne_zero _ _ h2)
  refine ⟨⟨hW, ?_⟩, ?_⟩
  · rw [hj, e0]
    exact L.pow.int_defined _ _ h0
  · simp only [one_mul, hj, e0, L.pow.pow_int, mul_zpow]
    ring

end OSR.Rubi
