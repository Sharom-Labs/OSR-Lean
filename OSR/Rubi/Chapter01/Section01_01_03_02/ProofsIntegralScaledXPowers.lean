module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.ScaledXPowersAcrossCut
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules089To105AndVersion4_16Rules074To075OfXPowerByRewriting

@[expose] public section
noncomputable section

/-! # Scaled binomial products without the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "xE" => Expr.var "x"
local notation "mE" => Expr.var "m"
local notation "cxE" => Expr.app2 OSR.BinaryOperation.mul (Expr.var "c") xE
local notation "binomial(" a "," b "," q ")" => Expr.pow
  (Expr.app2 OSR.BinaryOperation.add (Expr.var a)
    (Expr.app2 OSR.BinaryOperation.mul (Expr.var b) (Expr.pow xE (Expr.var "n")))) q

/-- At integral order the scaled and residual powers do not require the cut of `x`. -/
def rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting with
  id := rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting.heads

theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [binomial("a", "b", .var "p")] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d rfl; analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- At integral order the scaled and residual powers do not require the cut of `x`. -/
def rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [binomial("a1", "b1", .var "p"), binomial("a2", "b2", .var "p")] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl) <;> analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- At integral order the scaled and residual powers do not require the cut of `x`. -/
def rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting with
  id := rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting.heads

theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [binomial("a", "b", .var "p")] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d rfl; analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- At integral order the scaled and residual powers do not require the cut of `x`. -/
def rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [binomial("a1", "b1", .var "p"), binomial("a2", "b2", .var "p")] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl) <;> analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- At integral order the scaled and residual powers do not require the cut of `x`. -/
def rubi01_01_03_02Rule102XPowerOverBinomialRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_02Rule102XPowerOverBinomialRewriting with
  id := rubi01_01_03_02Rule102XPowerOverBinomialRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_02Rule102XPowerOverBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_02Rule102XPowerOverBinomialRewriting.heads

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_02Rule102XPowerOverBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule102XPowerOverBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_02Rule102XPowerOverBinomialRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [binomial("a", "b", .int (-1))] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d rfl; analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- At integral order the scaled and residual powers do not require the cut of `x`. -/
def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting with
  id := rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.heads

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [binomial("a", "b", .var "p")] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d rfl; analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- At integral order the scaled and residual powers do not require the cut of `x`. -/
def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.id ++ "IntegralXPowers"
  conditions := scaledXIntegralConditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut E [binomial("a1", "b1", .var "p"), binomial("a2", "b2", .var "p")] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl) <;> analytic_power_expression) (hold E hE).1 (hold E hE).2

/-- The point `x = -1`, with all binomial coefficients equal to `1`,
`c = -1`, `m = 3`, `n = 2`, `p = 3/2`, and `k(m) = 1`. -/
def ScaledBinomialIntegralXPowersExample (R : CalculusRule) : Prop :=
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun key => if key = "c" then -1 else if key = "m" then 3 else if key = "n" then 2 else if key = "p" then 3/2 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      (∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) R.body)

private theorem scaled_binomial_integral_example {R : CalculusRule}
    (hc : R.conditions = scaledXIntegralConditions)
    (ha : AnalyticPowerExpression "x" R.body)
    (hb : R.body = timesFactors (.pow cxE mE) [binomial("a", "b", .var "p")] ∨
      R.body = timesFactors (.pow cxE mE) [binomial("a", "b", .int (-1))] ∨
      R.body = timesFactors (.pow cxE mE) [binomial("a1", "b1", .var "p"), binomial("a2", "b2", .var "p")]) :
    ScaledBinomialIntegralXPowersExample R := by
  unfold ScaledBinomialIntegralXPowersExample
  rw [hc]
  dsimp only
  constructor
  · simp [scaledXIntegralConditions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    exact ⟨⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, ⟨3, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩⟩
  · refine (ha.local_complex _ _ ?_).2
    have hs : (2 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
    have h1 : (1 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
    have hn : (-1 : ℂ) ≠ 0 := by norm_num
    have he : (-1 : ℂ) ^ (2 : ℂ) = 1 := by rw [Complex.cpow_two]; norm_num
    rcases hb with hb | hb | hb <;> rw [hb] <;>
      simp [timesFactors, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Function.update,
        zpow_ofNat, Complex.cpow_ofNat, he, h1, hs, hn, Complex.mem_slitPlane_iff] <;>
      norm_num [Complex.cpow_two] <;> exact ⟨2, by norm_num⟩

theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingIntegralXPowers_instance :
    ScaledBinomialIntegralXPowersExample rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingIntegralXPowers :=
  scaled_binomial_integral_example rfl (by analytic_power_expression) (Or.inl rfl)

theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingIntegralXPowers_instance :
    ScaledBinomialIntegralXPowersExample rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingIntegralXPowers :=
  scaled_binomial_integral_example rfl (by analytic_power_expression) (Or.inr (Or.inr rfl))

theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingIntegralXPowers_instance :
    ScaledBinomialIntegralXPowersExample rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingIntegralXPowers :=
  scaled_binomial_integral_example rfl (by analytic_power_expression) (Or.inl rfl)

theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingIntegralXPowers_instance :
    ScaledBinomialIntegralXPowersExample rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingIntegralXPowers :=
  scaled_binomial_integral_example rfl (by analytic_power_expression) (Or.inr (Or.inr rfl))

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewritingIntegralXPowers_instance :
    ScaledBinomialIntegralXPowersExample rubi01_01_03_02Rule102XPowerOverBinomialRewritingIntegralXPowers :=
  scaled_binomial_integral_example rfl (by analytic_power_expression) (Or.inr (Or.inl rfl))

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingIntegralXPowers_instance :
    ScaledBinomialIntegralXPowersExample rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingIntegralXPowers :=
  scaled_binomial_integral_example rfl (by analytic_power_expression) (Or.inl rfl)

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingIntegralXPowers_instance :
    ScaledBinomialIntegralXPowersExample rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingIntegralXPowers :=
  scaled_binomial_integral_example rfl (by analytic_power_expression) (Or.inr (Or.inr rfl))

end OSR.Rubi
