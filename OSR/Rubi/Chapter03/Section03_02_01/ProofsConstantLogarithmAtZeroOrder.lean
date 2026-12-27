module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.ProofsRule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution
public import OSR.Rubi.Chapter03.Section03_02_01.ProofsRules019To025OfLinearPower
public import OSR.Toolkit.ZeroOrderLogarithm
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Factor a constant logarithm at zero order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `n=mn=0`, the logarithm is constant and the Möbius substitution is unnecessary. -/
def rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder : CalculusRule :=
  { rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate with
    id := "integration.rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.var "e")))) (.var "p")) (.var "I1")
    integrals := [("I1", (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")))]
    substs := []
    description := "Factor out the constant logarithm weight at zero order"
    conditions := [.eq (.var "n") (.int 0), .eq (.var "mn") (.int 0)] }

noncomputable def rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads : List HeadSemantics := []

theorem rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [real_pow_at_zero_order E _ _ hc.1, real_pow_at_zero_order E _ _ hc.2, mul_one] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, mul_comm]
  simp only [mul_comm x]
  tauto

theorem rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder_instance :
    ZeroOrderLogInstance rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate false := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_order_log_values [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    obtain ⟨hl, hr⟩ := hx
    zero_order_log_values [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]
    have hp : 0 < 1 + x := by linarith
    tauto
  · zero_order_log_values [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]

/-- At `n=mn=0`, the logarithm is constant and the Möbius substitution is unnecessary. -/
def rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder : CalculusRule :=
  { rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate with
    id := "integration.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.var "e")))) (.var "p")) (.var "I1")
    integrals := [("I1", (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")))]
    substs := []
    description := "Factor out the constant logarithm weight at zero order"
    conditions := [.eq (.var "n") (.int 0), .eq (.var "mn") (.int 0)] }

noncomputable def rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads : List HeadSemantics := []

theorem rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [real_pow_at_zero_order E _ _ hc.1, real_pow_at_zero_order E _ _ hc.2, mul_one] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, mul_comm]
  simp only [mul_comm x]
  tauto

theorem rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder_instance :
    ZeroOrderLogInstance rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate true := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_order_log_values [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    obtain ⟨hl, hr⟩ := hx
    zero_order_log_values [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]
    have hp : 0 < 1 + x := by linarith
    tauto
  · zero_order_log_values [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionZeroOrder, rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate]

end OSR.Rubi
