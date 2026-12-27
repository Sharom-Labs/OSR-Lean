module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.ProofsRule002WithLinearPower
public import OSR.Rubi.Chapter03.Section03_02_02.ProofsRules009To015OfTwoLinearPowers
public import OSR.Toolkit.ZeroOrderLogarithm
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Factor a constant logarithm at zero order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `n=mn=0`, the logarithm is constant and the Möbius substitution is unnecessary. -/
def rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder : CalculusRule :=
  { rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionNondegenerate with
    id := "integration.rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder"
    shape := .antiderivRec
    result := .app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.var "e")))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x")))))]
    substs := []
    description := "Factor out the constant logarithm weight at zero order"
    conditions := [.eq (.var "n") (.int 0), .eq (.var "mn") (.int 0)] }

noncomputable def rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder.heads : List HeadSemantics := []

theorem rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder.heads rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder, rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionNondegenerate] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [real_pow_at_zero_order E _ _ hc.1, real_pow_at_zero_order E _ _ hc.2, mul_one] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, mul_comm]
  simp only [mul_comm x]
  tauto

theorem rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder_instance :
    ZeroOrderLogInstance rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionNondegenerate false := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_order_log_values [rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder, rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionNondegenerate]
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    obtain ⟨hl, hr⟩ := hx
    zero_order_log_values [rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder, rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionNondegenerate]
    have hp : 0 < 1 + x := by linarith
    tauto
  · zero_order_log_values [rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionZeroOrder, rubi03_02_02Rule002LinearPowerTimesLinearTimesLinearInLogOfTwoLinearPowersReductionNondegenerate]

/-- At `n=mn=0`, the logarithm is constant and the Möbius substitution is unnecessary. -/
def rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder : CalculusRule :=
  { rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate with
    id := "integration.rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.var "e")))) (.var "p")) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))))]
    substs := []
    description := "Factor out the constant logarithm weight at zero order"
    conditions := [.eq (.var "n") (.int 0), .eq (.var "mn") (.int 0)] }

noncomputable def rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads : List HeadSemantics := []

theorem rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [real_pow_at_zero_order E _ _ hc.1, real_pow_at_zero_order E _ _ hc.2, mul_one] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, mul_comm]
  simp only [mul_comm x]
  tauto

theorem rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder_instance :
    ZeroOrderLogInstance rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate false := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_order_log_values [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    obtain ⟨hl, hr⟩ := hx
    zero_order_log_values [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]
    have hp : 0 < 1 + x := by linarith
    tauto
  · zero_order_log_values [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]

end OSR.Rubi
