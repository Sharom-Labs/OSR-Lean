module

public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedLocallyConstantFactor
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral order, the factor outside the normalized linear powers is `a^p`. -/
def rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder : CalculusRule :=
  { rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder"
    conditions := [.int (.var "p"), .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.var "a") (.int 0), .ne (.var "c") (.int 0)]
    result := .app2 .mul (.pow (.var "a") (.var "p")) (.var "I1")
    offCutComplex := [] }

def rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder.heads : List HeadSemantics := []

private def discriminant := Expr.app2 .add (.pow (.var "b") (.int 2))
  (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))

theorem rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder_holds_complex :
    rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter discriminant "S" (by decide) ?_ ?_
  · intro E env _
    simp [discriminant, HasValueOffCuts, Expr.closed, evalWithPowers,
      (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl]
  · refine ⟨by trivial, fun E _ => ?_⟩
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
    have h : ReductionHoldsForAllExponents I P "x"
        (rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder.withRootAsParameter discriminant "S").conditions
        (rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder.withRootAsParameter discriminant "S").body
        (rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder.withRootAsParameter discriminant "S").result
        (rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder.withRootAsParameter discriminant "S").integrals := by
      refine L.reduction_holds_of_constant_quotient (by decide) ?_ (by intros; rfl)
      intro env hc x hF
      simp only [CalculusRule.withRootAsParameter, CalculusRule.mapExpressions] at hc hF ⊢
      simp [rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewritingAtIntegralOrder,
        rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting, discriminant, Expr.replaceConstant, Condition.replaceConstant] at hc hF ⊢
      simp only [AllIntegrandsDefined]
      slope_values [rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting] at hc hF ⊢
      obtain ⟨hs2, ⟨j, hj⟩, hn, ha, hc⟩ := hc
      generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p, env "S" = s at *
      obtain rfl := hn
      subst p
      obtain ⟨hW, ⟨hn, -⟩, hT⟩ := hF
      have hX := L.pow_two_mul hn
      let U := 1 + 2 * c * P.pow x n * (b + s)⁻¹
      let V := 1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹
      have pr : (b + s) * (b + -1 * s) = 4 * a * c := by linear_combination -hs2
      have pn : (b + s) * (b + -1 * s) ≠ 0 := pr ▸ mul_ne_zero (mul_ne_zero (by norm_num) ha) hc
      have b1 := left_ne_zero_of_mul pn
      have b2 := right_ne_zero_of_mul pn
      have h1 := mul_inv_cancel₀ b1
      have h2 := mul_inv_cancel₀ b2
      have p1 : 4 * a * c * ((b + s)⁻¹ * (b + -1 * s)⁻¹) = 1 := by
        linear_combination (b + s) * (b + s)⁻¹ * h2 + h1 - (b + s)⁻¹ * (b + -1 * s)⁻¹ * pr
      have p2 : 2 * a * c * ((b + s)⁻¹ + (b + -1 * s)⁻¹) = b := by
        linear_combination -2 * a * c * (b + s)⁻¹ * h2 - 2 * a * c * (b + -1 * s)⁻¹ * h1 + b * p1
      have ev : a + b * P.pow x n + c * P.pow x (2 * n) = a * U * V := by
        rw [hX]
        dsimp [U, V]
        linear_combination -P.pow x n * p2 - c * P.pow x n ^ 2 * p1
      have hn0 : a * U * V ≠ 0 := ev ▸ L.pow.ne_zero _ _ hT
      refine ⟨⟨⟨hW, ⟨hn, b1⟩, L.pow.int_defined U j (right_ne_zero_of_mul (left_ne_zero_of_mul hn0))⟩,
          ⟨hn, b2⟩, L.pow.int_defined V j (right_ne_zero_of_mul hn0)⟩,
        L.pow.int_defined a j ha, ?_⟩
      simp only [ev, L.pow.pow_int, mul_zpow, U, V]
      ring
    exact h

end OSR.Rubi
