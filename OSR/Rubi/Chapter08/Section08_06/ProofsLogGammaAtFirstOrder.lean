module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.StatedRules001To025
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Rubi.Chapter08.Section08_06.Lemmas
import OSR.Toolkit.BranchCutPoints
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem gamma_first (z : ℂ) : complexIncompleteGamma 1 z = Complex.exp (-z) := by
  have H (w : ℂ) : HasDerivAt (fun v => complexIncompleteGamma 1 v - Complex.exp (-v)) 0 w := by
    have h : w ∈ incompleteGammaDomain (1 : ℂ) := .inr ⟨0, by simp⟩
    simpa [gammaIntegrand] using (hasDerivAt_complexIncompleteGamma h).fun_sub
      (((hasDerivAt_id' w).neg).cexp)
  have e := is_const_of_deriv_eq_zero (fun w => (H w).differentiableAt) (fun w => (H w).deriv) z 1
  have h₁ : complexIncompleteGamma 1 1 = Complex.exp (-1) := by
    simp [complexIncompleteGamma, OSR.ThirdParty.LeanDLMF.primitive, incompleteGammaAtOne, gammaIntegrand]
    simpa [gammaIntegrand] using (integral_exp_mul_complex_Ioi (a := -1) (by norm_num) 1)
  rw [h₁, sub_self] at e
  exact sub_eq_zero.mp e

private theorem gamma_log_first {a b c d t : ℂ} (h : b * d = 1) (ht : c * t ≠ 0) :
    complexIncompleteGamma 1 (d * (a + b * Complex.log (c * t))) = Complex.exp (-(a * d)) * (c * t)⁻¹ := by
  rw [gamma_first, show -(d * (a + b * Complex.log (c * t))) = -(a * d) + -(b * d) * Complex.log (c * t) by ring,
    h, neg_one_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_log ht]

def gammaLogFirstOrderConditions : List Condition := [ .eq (.var "p") (.int 1), .eq (.var "n") (.int 1),
  .eq (.app2 .mul (.var "b") (.var "d")) (.int 1)]

def gammaLogFirstOrderFactor : Expr := .app2 .mul (.app1 .exp (.app1 .neg (.app2 .mul (.var "a") (.var "d"))))
  (.pow (.var "c") (.int (-1)))

/-- For the first Gamma order and unit logarithmic weight, the source is a constant divided by `x`. -/
def rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder : CalculusRule :=
  { rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction with
    id := "integration.rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder"
    shape := .antideriv
    conditions := gammaLogFirstOrderConditions
    result := .app2 .mul gammaLogFirstOrderFactor (.app1 .ln (.app1 .neg (.var "x")))
    integrals := []
    offCutComplex := [.app1 .neg (.var "x")]
    excluded := [] }

noncomputable def rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder.heads : List HeadSemantics := [Heads.incompleteGamma]

theorem rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder_holds_complex :
    rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder.HoldsForAllExponentsWithHeads
      rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  let H := Section08_06.IncompleteGammaDerivativeLaws.complex hE
  have L := PowerDerivativeLaws.complexWithHeads E
  refine ⟨?_, antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane
    fun env hcs t hF => ?_⟩
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
    simp only [rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder, List.mem_singleton] at he
    subst e
    refine ⟨.of_forall fun _ => by trivial, fun _ => -1, .of_forall fun v => ?_⟩
    exact ⟨(by simpa [exprValue] using (hasDerivAt_id' v).fun_neg), neg_ne_zero.mpr one_ne_zero⟩
  simp [rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder, gammaLogFirstOrderConditions, gammaLogFirstOrderFactor,
    rubi08_06Rule021IncompleteGammaOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, L.pow_neg_one,
    CalculusRule.awayFromBranchCuts] at hcs hF ⊢
  obtain ⟨hp, hn, hb⟩ := hcs
  simp only [hp, hn, L.pow_one] at hF ⊢
  have h0 : env "c" * t ≠ 0 := hF.1.1.2.self_of_nhds
  have hD := (((Complex.hasStrictDerivAt_log hF.2.self_of_nhds).hasDerivAt.comp t (hasDerivAt_id' t).neg).const_mul
    (Complex.exp (-(env "a" * env "d")) * (env "c")⁻¹))
  refine ⟨⟨.inl (left_ne_zero_of_mul h0), hF.2.mono fun _ hz => Complex.slitPlane_ne_zero hz⟩, hD.congr_deriv ?_⟩
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  rw [gamma_log_first hb h0]
  simp [mul_assoc, mul_comm]

/-- For the first Gamma order, unit logarithmic weight and a linear outer factor, the source is constant. -/
def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder : CalculusRule :=
  { rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction with
    id := "integration.rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder"
    shape := .antideriv
    conditions := .eq (.var "m") (.int 1) :: gammaLogFirstOrderConditions
    result := .app2 .mul (.app2 .mul (.var "e") gammaLogFirstOrderFactor) (.var "x")
    integrals := []
    offCutComplex := []
    excluded := [] }

noncomputable def rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder.heads : List HeadSemantics := [Heads.incompleteGamma]

theorem rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder_holds_complex :
    rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder.HoldsForAllExponentsWithHeads
      rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_complex, fun E hE env hc t hF => ?_⟩
  let H := Section08_06.IncompleteGammaDerivativeLaws.complex hE
  have L := PowerDerivativeLaws.complexWithHeads E
  simp [rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReductionAtFirstOrder, gammaLogFirstOrderConditions, gammaLogFirstOrderFactor,
    rubi08_06Rule023XPowerTimesIncompleteGammaOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, L.pow_neg_one] at hc hF ⊢
  obtain ⟨hm, hp, hn, hb⟩ := hc
  simp only [hm, hp, hn, L.pow_one] at hF ⊢
  have h0 : env "c" * t ≠ 0 := hF.2.1.2.self_of_nhds
  refine ⟨.inl (left_ne_zero_of_mul h0), ((hasDerivAt_id' t).const_mul _).congr_deriv ?_⟩
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  rw [gamma_log_first hb h0]
  rw [mul_inv]
  field_simp [right_ne_zero_of_mul h0]

end OSR.Rubi
