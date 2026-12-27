module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmLinear

/-! # Integration by parts against two independent square-root factors. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The first shared integral retains both roots, so it has the source's root domain. -/
def rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots : CalculusRule :=
  let affine := fun f g => Expr.app2 .add (.var f) (.app2 .mul (.var g) (.var "x"))
  let root := fun f g => Expr.app2 .root (affine f g) (.int 2)
  { rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts with
    id := "integration.rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots"
    conditions := []
    offCutComplex := []
    integrals := [("I1", .pow (.app2 .mul (root "f1" "g1") (root "f2" "g2")) (.int (-1))),
      ("I2", .app2 .mul (.var "I1") (.pow (affine "d" "e") (.int (-1))))] }

/-- No additional heads are used. -/
def rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.heads : List HeadSemantics := []

theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (A : InterpretationLaws I P) (L : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.conditions rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.body rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.result rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.integrals := by
  have K := A.pow
  intro env _ t hF Φ hΦ
  simp [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hF hΦ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f1" = f1, env "g1" = g1,
    env "f2" = f2, env "g2" = g2, env "n" = n at *
  have h := hF.self_of_nhds
  refine ⟨⟨hF.mono fun _ w => w.2, hF.mono fun _ w => .inl (K.ne_zero _ _ w.1.1)⟩,
    hF.mono fun _ w => w.1, ?_⟩
  refine ((hΦ.1.fun_mul (deriv_add_ln_linear K L a b h.1.1 h.1.2)).fun_add
    (hΦ.2.const_mul (b * e * n)).fun_neg).congr_deriv ?_
  ring

theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots_holds_real : rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.HoldsForAllExponentsWithHeads rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.heads],
    fun E _ => rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- One intercept can be negative, even with a constant logarithm. -/
theorem rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots_instance :
    let env : String → ℝ := fun k => if k = "f1" then -1 else if k = "g1" then 2 else if k = "e" then 0 else 1
    AllConditionsHold .real .real env rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.conditions ∧ TermIsDefined .real .real env rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots.body := by
  norm_num [rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByPartsSeparateRoots, rubi03_03Rule017LinearInLogOfLinearPowerOverTwoSqrtsOfLinearByParts, AllConditionsHold, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, intValue?_eq_some_iff, PowerExtension.real, Function.update]

end OSR.Rubi
