module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_02.StatedRules001To003
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_02.ProofsRule001LinearPowerTimesExpPowerOverBinomialInExpReduction
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Integration by parts for an arbitrary power of the affine weight

The real versions already use the logarithm of the absolute value. Here we retain
complex analyticity by using the principal logarithm on its slit plane. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The release rule's complex formula needs no integrality of `m`. -/
def rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders : CalculusRule :=
  { rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction with
    id := "integration.rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.2 (c+d x)^m (F^(g (e+f x)))^n (a+b (F^(g (e+f x)))^n)^p.m:1"
    offCutReal := []
    conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0),
      .ne (.var "g") (.int 0), .ne (.var "n") (.int 0), .ne (.var "F") (.int 1)] }

noncomputable def rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.heads : List HeadSemantics := []

/-- The list copy of the same reduction, with the sign of the residual coefficient gathered. -/
def rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders : CalculusRule :=
  { rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders with
    id := "integration.rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders"
    legacyId := some "rubi:2 Exponentials/2.2 (c+d x)^m (F^(g (e+f x)))^n (a+b (F^(g (e+f x)))^n)^p:1"
    provenance := rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopy.provenance
    conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0),
      .ne (.var "g") (.int 0), .ne (.var "n") (.int 0), .ne (.var "F") (.int 1)] }

noncomputable def rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders.heads : List HeadSemantics := []

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F' : Expr}

private theorem rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I P)
    (O : IsRestrictionOffBranchCuts I P rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction.body F'
      [.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g")
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.var "a") (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.conditions F' rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction.result rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction.integrals := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually_defined_and_hasDifferentiableLogarithmAt hF
  simp [rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨ha, hb, hf, hg, hn, h1⟩ := hcs
  have hX : IsExponentialBase I P F := Section02_02.isExponentialBase_of_eventually_linear_exponent_defined B hf hg (hF.mono fun _ h => h.1.1.2.1)
  have hL := B.ln_ne _ hX.1 h1
  have hm : ∀ v, P.powDefined (c + d * v) m → P.powDefined (c + d * v) (m + -1) := fun v h =>
    (A.pow_eq_pow_mul_pow_mul_zpow K 1 0 (-1) (m + -1) h h (by push_cast; ring)).1
  refine ⟨hF.mono fun v h => ⟨hm v h.1.1.1, ⟨h.1.1.2, .inl ha⟩, h.2.1.1⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · filter_upwards [hF] with v h
    simp [h.1.1, h.2.1.1, hX.1, ha, hb, hf, hg, hn, hL]
  · have h0 := hF.self_of_nhds
    exact Section02_02.hasDerivAt_parts_log_one_add_exponential K C B ha hb hf hg hn h1 hX h0.1.1.1 h0.1.1.2.2 (h0.2.ne_zero C) h0.2.strict.hasDerivAt hΦ

end

theorem rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders_holds_off_all_cuts : rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.HoldsOffAllCutsWithHeads rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.heads], fun E _ => ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one, -eventually_and] at hcs hF ⊢
      obtain ⟨ha, hb, hf, hg, hn, h1⟩ := hcs
      exact ⟨hF.mono fun v h => ⟨h.1.2, .inl ha⟩,
        Section02_02.hasNonzeroDerivativeNear_one_add_nested_exponential E ha hb hf hg hn h1 (hF.mono fun _ h => h.1.2)⟩,
    rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (TrigAndExpLaws.complexWithHeads E) (ExponentialBaseLaws.complex E)
      (.complex E _ _)⟩⟩

theorem rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders_holds_complex : rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.HoldsForAllExponentsWithHeads rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders_holds_off_all_cuts

theorem rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders_holds_complex :
    rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders.HoldsForAllExponentsWithHeads rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders_holds_off_all_cuts

example :
    let env : String → ℂ := fun k =>
      if k = "x" ∨ k = "e" then 0 else if k = "m" then 2⁻¹ else if k = "F" then 2 else 1
    AllConditionsHold .complex .complex env rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.conditions ∧
    TermIsDefined .complex .complex env rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders.body := by
  norm_num [AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers,
    rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff]

example :
    let env : String → ℂ := fun k =>
      if k = "x" ∨ k = "e" then 0 else if k = "m" then 2⁻¹ else if k = "F" then 2 else 1
    AllConditionsHold .complex .complex env rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders.conditions ∧
    TermIsDefined .complex .complex env rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders.body := by
  norm_num [AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers,
    rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionListCopyForAllOrders, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReductionForAllOrders, rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff]

end OSR.Rubi
