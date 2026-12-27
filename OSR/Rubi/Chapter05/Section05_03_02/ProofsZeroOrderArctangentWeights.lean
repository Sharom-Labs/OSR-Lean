module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules001To022
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
public import OSR.Toolkit.ZeroOrderArctangent
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Factoring a constant inverse-tangent weight at zero order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `n=0` move the constant angle factor outside the integral. -/
def rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder : CalculusRule :=
  { rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction with
    id := "integration.rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder"
    result := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.var "c")))) (.var "p")) (.var "I1")
    integrals := [("I1", (.pow (.var "x") (.var "m")))]
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder.heads rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder, rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  rw [arctan_zero_order_pow E _ _ _ hc] at hF ⊢
  simp [assignmentWithIntegrals, evalWithPowers, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one, mul_comm]
  tauto

theorem rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction false := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder, rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder, rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    have hxi : x.re = 0 → x.im ≠ 0 := by simpa [Complex.ext_iff] using hx
    have hp : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by norm_num⟩
    have hs : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    tauto
  · integral_cut_point_values [rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReductionZeroOrder, rubi05_03_02Rule007XPowerTimesPowerOfLinearInArctanOfXPowerReduction]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

/-- At `n=0` move the constant angle factor outside the integral. -/
def rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder : CalculusRule :=
  { rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction with
    id := "integration.rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder"
    result := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.var "c") (.int (-1)))))) (.var "p")) (.var "I1")
    integrals := [("I1", (.pow (.var "x") (.var "m")))]
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder.heads rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder, rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  rw [arctan_zero_order_pow E _ _ _ hc] at hF ⊢
  simp [assignmentWithIntegrals, evalWithPowers, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one, mul_comm]
  tauto

theorem rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction true := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder, rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder, rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    have hxi : x.re = 0 → x.im ≠ 0 := by simpa [Complex.ext_iff] using hx
    have hp : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by norm_num⟩
    have hs : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    tauto
  · integral_cut_point_values [rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReductionZeroOrder, rubi05_03_02Rule008XPowerTimesPowerOfLinearInArccotOfXPowerReduction]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

/-- At `n=0` move the constant angle factor outside the integral. -/
def rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder : CalculusRule :=
  { rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting with
    id := "integration.rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder"
    result := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.var "c")))) (.var "p")) (.var "I1")
    integrals := [("I1", (.pow (.var "x") (.var "m")))]
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder.heads rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder, rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  rw [arctan_zero_order_pow E _ _ _ hc] at hF ⊢
  simp [assignmentWithIntegrals, evalWithPowers, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one, mul_comm]
  tauto

theorem rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting false := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder, rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder, rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    have hxi : x.re = 0 → x.im ≠ 0 := by simpa [Complex.ext_iff] using hx
    have hp : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by norm_num⟩
    have hs : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    tauto
  · integral_cut_point_values [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewritingZeroOrder, rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

/-- At `n=0` move the constant angle factor outside the integral. -/
def rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder : CalculusRule :=
  { rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting with
    id := "integration.rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder"
    result := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.var "c") (.int (-1)))))) (.var "p")) (.var "I1")
    integrals := [("I1", (.pow (.var "x") (.var "m")))]
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder.heads rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder, rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  rw [arctan_zero_order_pow E _ _ _ hc] at hF ⊢
  simp [assignmentWithIntegrals, evalWithPowers, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one, mul_comm]
  tauto

theorem rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting true := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder, rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder, rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    have hxi : x.re = 0 → x.im ≠ 0 := by simpa [Complex.ext_iff] using hx
    have hp : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by norm_num⟩
    have hs : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    tauto
  · integral_cut_point_values [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewritingZeroOrder, rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

end OSR.Rubi
