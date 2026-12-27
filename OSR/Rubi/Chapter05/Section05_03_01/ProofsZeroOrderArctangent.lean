module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_01.StatedRules001To010
public import OSR.Rubi.Chapter05.Section05_03_01.StatedRules003To008
public import OSR.Toolkit.ZeroOrderArctangent
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Closed forms for zero-order arctangent and arccotangent factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A locally defined constant integrand `F` has primitive `x * F`. -/
private theorem arctan_const_primitive (E : HeadInterpretation ℂ) {cs : List Condition} {F : Expr}
    (h : ∀ env, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env cs → ∃ C : ℂ, ∀ v,
        exprValue (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env "x" v) F = C) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" cs F (.app2 .mul (.var "x") F) := by
  refine (InterpretationLaws.complexWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  obtain ⟨C, hC⟩ := h env hc
  refine ⟨fun v => v * C, C, ((hasDerivAt_id' t).mul_const C).congr_deriv (one_mul C), (hC t), ?_⟩
  exact hF.mono fun v hv => ⟨⟨trivial, hv⟩, by simp [exprValue, hC]⟩

/-- At `n=0`, the original integrand is constant in `x`. -/
def rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder : CalculusRule :=
  { rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction with
    id := "integration.rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder"
    shape := .antideriv
    result := .app2 .mul (.var "x") rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction.body
    integrals := []
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder.heads rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder.heads], fun E _ => ?_⟩
  refine arctan_const_primitive E fun env hc => ?_
  simp only [rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder, rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction] at hc ⊢
  read_rule at hc ⊢
  exact ⟨_, fun v => by rw [arctan_zero_order_pow E _ _ _ hc]⟩

/-- At `n=0`, the original integrand is constant in `x`. -/
def rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder : CalculusRule :=
  { rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction with
    id := "integration.rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder"
    shape := .antideriv
    result := .app2 .mul (.var "x") rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction.body
    integrals := []
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder.heads rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder.heads], fun E _ => ?_⟩
  refine arctan_const_primitive E fun env hc => ?_
  simp only [rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder, rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction] at hc ⊢
  read_rule at hc ⊢
  exact ⟨_, fun v => by rw [arctan_zero_order_pow E _ _ _ hc]⟩

/-- At `n=0`, the original integrand is constant in `x`. -/
def rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder : CalculusRule :=
  { rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting with
    id := "integration.rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder"
    shape := .antideriv
    result := .app2 .mul (.var "x") rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting.body
    integrals := []
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder.heads rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder.heads], fun E _ => ?_⟩
  refine arctan_const_primitive E fun env hc => ?_
  simp only [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder, rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting] at hc ⊢
  read_rule at hc ⊢
  exact ⟨_, fun v => by rw [arctan_zero_order_pow E _ _ _ hc]⟩

/-- At `n=0`, the original integrand is constant in `x`. -/
def rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder : CalculusRule :=
  { rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting with
    id := "integration.rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder"
    shape := .antideriv
    result := .app2 .mul (.var "x") rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting.body
    integrals := []
    offCutComplex := []
    description := "Integrate the constant inverse-tangent factor at zero order"
    conditions := [.eq (.var "n") (.int 0)] }

noncomputable def rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder.heads : List HeadSemantics := []

theorem rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder.heads rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder.heads], fun E _ => ?_⟩
  refine arctan_const_primitive E fun env hc => ?_
  simp only [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder, rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting] at hc ⊢
  read_rule at hc ⊢
  exact ⟨_, fun v => by rw [arctan_zero_order_pow E _ _ _ hc]⟩

theorem rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction false := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder, rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder, rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    exact .inr ⟨by simpa [Complex.ext_iff] using hx, ⟨0, by norm_num⟩⟩
  · integral_cut_point_values [rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReductionZeroOrder, rubi05_03_01Rule001PowerOfLinearInArctanOfXPowerReduction]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

theorem rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction true := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder, rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder, rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    exact .inr ⟨by simpa [Complex.ext_iff] using hx, ⟨0, by norm_num⟩⟩
  · integral_cut_point_values [rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReductionZeroOrder, rubi05_03_01Rule002PowerOfLinearInArccotOfXPowerReduction]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

theorem rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting false := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder, rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder, rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    exact .inr ⟨by simpa [Complex.ext_iff] using hx, ⟨0, by norm_num⟩⟩
  · integral_cut_point_values [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewritingZeroOrder, rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

theorem rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder_instance :
    ZeroOrderArctanInstance rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting true := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder, rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0)] with x hx
    integral_cut_point_values [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder, rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_zero, sub_add_cancel, Complex.ext_iff]
    exact .inr ⟨by simpa [Complex.ext_iff] using hx, ⟨0, by norm_num⟩⟩
  · integral_cut_point_values [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewritingZeroOrder, rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting]
    norm_num [zeroOrderArctanEnv, zero_order_arctan_rad, Complex.cpow_neg, Complex.ext_iff, Complex.normSq_apply]

end OSR.Rubi
