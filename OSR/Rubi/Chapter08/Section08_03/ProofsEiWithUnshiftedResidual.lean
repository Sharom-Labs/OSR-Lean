module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! Write the Ei integration-by-parts residual without introducing new powers of the coordinate. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

local notation "src" => rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction
local notation "X" => Expr.app2 BinaryOperation.mul (Expr.var "e") (Expr.var "x")
local notation "U" => Expr.app2 BinaryOperation.add (Expr.var "a") (Expr.app2 BinaryOperation.mul (Expr.var "b")
  (Expr.app1 UnaryOperation.ln (Expr.app2 BinaryOperation.mul (Expr.var "c") (Expr.pow (Expr.var "x") (Expr.var "n")))))
local notation "Z" => Expr.app2 BinaryOperation.mul (Expr.var "d") U
local notation "M" => Expr.app2 BinaryOperation.add (Expr.var "m") (Expr.int 1)

/-- Keep the exponential in the residual instead of moving its monomial factor into a shifted power. -/
def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual : CalculusRule := { src with
  id := "integration.rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual"
  legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:22"
  result := .app2 .add
    (.app2 .mul (.app2 .mul (.pow X M) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [Z])))
      (.pow (.app2 .mul (.var "e") M) (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow M (.int (-1)))) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow X (.var "m")) (.app1 .exp Z)) (.pow U (.int (-1))))]
  offCutComplex := []
  conditions := [.ne (.var "m") (.int (-1)), .ne (.var "e") (.int 0)] }

local notation "r" => rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual

noncomputable def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual.heads : List HeadSemantics := [Heads.expIntegralEi]

theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual_holds_real :
    rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual.HoldsForAllExponentsWithHeads rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual.heads, Heads.expIntegralEi], fun E hE env hcs t hF => ?_⟩
  have ei := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE
  have K := PowerDerivativeLaws.realWithHeads E
  have L := LogDerivativeLaws.real_with_heads E
  simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithUnshiftedResidual, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, assignmentWithIntegralValues, ei.head, ei.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hm', he⟩ := hcs
  obtain ⟨hp, ⟨hn, hl⟩, hd, hD⟩ := hF
  have hm : m + 1 ≠ 0 := fun h => hm' (eq_neg_of_add_eq_zero_left h)
  have h3 := eventually_pow_defined_of_int_shift K 1 hp (show m + 1 = m + ((1 : ℤ) : ℝ) by norm_num)
  have hxe : HasDerivAt (fun v : ℝ => e * v) e t := by simpa using (hasDerivAt_id' t).const_mul e
  have D1 := K.hasDerivAt_comp_div (f := fun v => e * v) h3.self_of_nhds hxe
  have hP1 := K.pow_add_int (e * t) m 1 (K.ne_zero _ _ hp.self_of_nhds)
  have h6 := hD.mono fun x h => Or.inl h (b := (PowerExtension.realWithHeads E).powDefined (a + b * (FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow x n)) (-1))
  have D4 := ei.hasDerivAt_comp_linear_ln_monomial K L hn.self_of_nhds hl.self_of_nhds (mul_ne_zero hd hD.self_of_nhds) (mul_ne_zero hd hD.self_of_nhds)
  refine ⟨by from_hyps, fun Φ hΦ => ⟨by from_hyps, ?_⟩⟩
  refine (((D1.fun_mul D4).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    (hΦ.const_mul (b * n * (m + 1)⁻¹)).fun_neg).congr_deriv ?_
  rw [show ((1 : ℤ) : ℝ) = 1 by norm_num] at hP1
  simp only [zpow_one] at hP1
  rw [hP1]
  have ht := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  rw [show (FieldInterpretation.real.withHeadInterpretation E).exp = FieldInterpretation.real.exp from rfl]

  field_simp [hD.self_of_nhds]
  ring

end OSR.Rubi
