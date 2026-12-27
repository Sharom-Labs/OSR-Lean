module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.ZeroOrderArctangent
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Factoring a constant inverse-tangent weight at zero order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `n=0` move the constant angle factor outside the integral. -/
def rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder : CalculusRule :=
  { rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion with
    id := "integration.rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder"
    result := .app2 .mul (.app1 .arctan (.var "c")) (.var "I1")
    integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.pow (.var "x") (.int (-1)))))]
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder.heads rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder, rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  rw [arctan_zero_order_pow E _ _ _ hc] at hF ⊢
  simp [assignmentWithIntegrals, evalWithPowers, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one, mul_comm]
  exact ⟨⟨hF.1.1, hF.2⟩, hF.1.2.2, by ring⟩

theorem rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion false := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder, rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder, rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    have hxi : x.re = 0 → x.im ≠ 0 := by simpa [Complex.ext_iff] using hx
    have hp : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by norm_num⟩
    have hs : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    tauto
  · integral_cut_point_values [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansionZeroOrder, rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

/-- At `n=0` move the constant angle factor outside the integral. -/
def rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder : CalculusRule :=
  { rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion with
    id := "integration.rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder"
    result := .app2 .mul (.app1 .arctan (.pow (.var "c") (.int (-1)))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.pow (.var "x") (.int (-1)))))]
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder.heads rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder, rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  rw [arctan_zero_order_pow E _ _ _ hc] at hF ⊢
  simp [assignmentWithIntegrals, evalWithPowers, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one, mul_comm]
  exact ⟨⟨hF.1.1, hF.2⟩, ⟨hF.1.2.1.2, hF.1.2.2⟩, by ring⟩

theorem rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion true := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder, rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder, rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    have hxi : x.re = 0 → x.im ≠ 0 := by simpa [Complex.ext_iff] using hx
    have hp : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by norm_num⟩
    have hs : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    tauto
  · integral_cut_point_values [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansionZeroOrder, rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

end OSR.Rubi
