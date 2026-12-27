module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.WeightedIntegral

@[expose] public noncomputable section

/-! # Take out a locally constant monomial ratio without differentiating the logarithm -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- In ℝ, ensure the newly introduced power of `x` is defined. -/
def rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithRealScalingCondition : CalculusRule :=
  { rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting with
    id := "integration.rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithRealScalingCondition"
    conditions := [.or (.int (.var "m")) (.gt (.var "d") (.int 0))] }

/-- Off the cut of `x`, the new power is defined for every order. -/
def rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithUnsplitPowerOffCut : CalculusRule :=
  { rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting with
    id := "integration.rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithUnsplitPowerOffCut"
    conditions := []
    offCutComplex := [.var "x"] }

def rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithUnsplitPowerOffCut.heads : List HeadSemantics := []

private theorem hasDerivAt_monomial_ratio {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {d x m : 𝕜} (hD : P.powDefined (d * x) m) (hX : P.powDefined x m) :
    HasDerivAt (fun v => P.pow (d * v) m * (P.pow v m)⁻¹) 0 x := by
  have hd := K.ne_zero _ _ hD
  have hd0 := left_ne_zero_of_mul hd
  have hx := K.ne_zero _ _ hX
  have hp := A.ne_zero _ _ hX
  have g := K.hasDerivAt_comp_div hX (hasDerivAt_id' x)
  refine ((K.hasDerivAt_const_mul_pow_div hD).fun_mul (g.fun_inv hp)).congr_deriv ?_
  field_simp
  ring

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithRealScalingCondition_holds_real :
    rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithRealScalingCondition.HoldsForAllExponents .real := by
  have L := InterpretationLaws.real
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have h := hc _ List.mem_cons_self
  simp only [L.evalWithPowers_eq_exprValue_and_defined_iff,
    L.conditionHoldsWithPowers_iff_conditionHolds] at h hF ⊢
  simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithRealScalingCondition, rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at h hF ⊢
  obtain ⟨hm, hh⟩ := hF
  have ⟨hx, _⟩ := PowerDefinedOfPositiveScaleLaw.real.mul_pow_of_int_or_pos L.alg h hm
  have hp := L.alg.ne_zero _ _ hx
  exact ⟨⟨hm, hx, hp⟩, ⟨hx, hh⟩, by field_simp, hasDerivAt_monomial_ratio L.pow L.alg hm hx⟩

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithUnsplitPowerOffCut_holds_complex :
    rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithUnsplitPowerOffCut.HoldsForAllExponentsWithHeads rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithUnsplitPowerOffCut.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithUnsplitPowerOffCut.heads], fun E _ => ⟨?_, ?_⟩⟩
  · exact branchCutsAreThin_of_moves (by decide)
  have L := InterpretationLaws.complexWithHeads E
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env _ x hF => ?_
  simp only [CalculusRule.awayFromBranchCuts] at hF ⊢
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_cons_self ..)).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp only [rubi03_01_02Rule008XPowerOverLogOfXPowerRewritingWithUnsplitPowerOffCut, rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hx ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF hx ⊢
  obtain ⟨hm, hh⟩ := hF
  have hX : (PowerExtension.complexWithHeads E).powDefined x (env "m") := .inl hx
  have hp := L.alg.ne_zero _ _ hX
  exact ⟨⟨hm, hX, hp⟩, ⟨hX, hh⟩, by field_simp, hasDerivAt_monomial_ratio L.pow L.alg hm hX⟩

end OSR.Rubi
