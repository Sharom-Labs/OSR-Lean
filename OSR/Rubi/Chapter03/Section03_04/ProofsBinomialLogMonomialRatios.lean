module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BasePowers
import OSR.Toolkit.LocallyConstantFactor

@[expose] public noncomputable section

/-! # Normalizing the monomial weight of a binomial logarithm -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Either `x ^ m` is an integer power, the inner `x ^ n` forces `x` off the
cut, or the original base `f*x` has a positive real scale. -/
def binomialLogMonomialDomain : Condition :=
  .or (.int (.var "m")) (.or (.nint (.var "n")) (.gt (.var "f") (.int 0)))

private theorem binomial_log_monomial_defined {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P)
    {F : Expr} (h₁ : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (h₂ : (!((.pow (.app2 .mul (.var "f") (.var "x")) (.var "m") : Expr).isArgList) &&
      (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m") : Expr).occurs F) = true) :
    MonomialDefined I P [.ne (.var "f") (.int 0), binomialLogMonomialDomain] F "m" := by
  intro env hc x hF
  have hx := L.powDefined_x_of_pow_occurs (by decide) hF h₁
  have hfx := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) hF h₂
  read_values at hfx
  have h := hc.conditionHolds_of_contains_condition (c := binomialLogMonomialDomain) (by decide)
  simp [binomialLogMonomialDomain, ConditionHolds, TermIsDefined, exprValue] at h
  rcases h with ⟨k, hk⟩ | hn | hf
  · rw [hk]
    exact L.pow.int_defined _ k (L.pow.ne_zero _ _ hx)
  · exact A _ hx (fun ⟨k, hk⟩ => hn k hk)
  · exact U _ _ _ (Or.inr hf) hfx

def rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain : CalculusRule :=
  { rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting with
    id := "integration.rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:8"
    conditions := [.or (.int (.var "m")) (.or (.nint (.var "n")) (.gt (.var "f") (.int 0)))] }

private theorem rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_of_laws {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.conditions rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.body rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.result rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.integrals := by
  have hh : ReductionHoldsForAllExponents I P "x" [.ne (.var "f") (.int 0), binomialLogMonomialDomain]
      rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.body rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.result rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.integrals :=
    L.reductionHolds_mul_const_pow_div_pow "f" "m" [] (by decide)
      (binomial_log_monomial_defined L A U (by decide) (by decide))
  intro env hc t hF
  have hfx := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds) (by decide)
  read_values at hfx
  have hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ hfx)
  apply hh env ?_ t hF
  simpa [AllConditionsHold, binomialLogMonomialDomain, rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using
    And.intro hf (hc _ List.mem_cons_self)

theorem rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_real : rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.HoldsForAllExponents .real :=
  rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_of_laws .real NonintegerPowerImpliesAllPowers.real PowerDefinedOfPositiveScaleLaw.real

theorem rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_complex : rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_of_laws .complex NonintegerPowerImpliesAllPowers.complex PowerDefinedOfPositiveScaleLaw.complex

def rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain : CalculusRule :=
  { rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting with
    id := "integration.rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:10"
    conditions := [.or (.int (.var "m")) (.or (.nint (.var "n")) (.gt (.var "f") (.int 0)))] }

private theorem rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_of_laws {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.conditions rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.body rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.result rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.integrals := by
  have hh : ReductionHoldsForAllExponents I P "x" [.ne (.var "f") (.int 0), binomialLogMonomialDomain]
      rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.body rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.result rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.integrals :=
    L.reductionHolds_mul_const_pow_div_pow "f" "m" [] (by decide)
      (binomial_log_monomial_defined L A U (by decide) (by decide))
  intro env hc t hF
  have hfx := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds) (by decide)
  read_values at hfx
  have hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ hfx)
  apply hh env ?_ t hF
  simpa [AllConditionsHold, binomialLogMonomialDomain, rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using
    And.intro hf (hc _ List.mem_cons_self)

theorem rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_real : rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.HoldsForAllExponents .real :=
  rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_of_laws .real NonintegerPowerImpliesAllPowers.real PowerDefinedOfPositiveScaleLaw.real

theorem rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_complex : rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_holds_of_laws .complex NonintegerPowerImpliesAllPowers.complex PowerDefinedOfPositiveScaleLaw.complex

/-- The positive scale permits a half-order weight even when the inner power has
integer order. The outer log power has negative half order. -/
def binomialMonomialSample {K : Type} [Field K] (s : String) : K :=
  if s = "m" then 1/2 else if s = "q" then -(1/2) else if s = "b" ∨ s = "e" then 0 else 1

theorem rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_instance_real :
    (∀ c ∈ rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.conditions, ConditionHoldsWithPowers .real .real binomialMonomialSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update binomialMonomialSample "x" v) rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    change c ∈ [binomialLogMonomialDomain] at hc
    obtain rfl := List.mem_singleton.mp hc
    right; right
    norm_num [binomialLogMonomialDomain, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, DefinedWithPowers, evalWithPowers, binomialMonomialSample, FieldInterpretation.real]
  · have hpos : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hpos] with v hv
    norm_num [rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain, rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting, binomialMonomialSample, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_one, hv]

theorem rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_instance_complex :
    (∀ c ∈ rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex binomialMonomialSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.varyingVariables (Function.update binomialMonomialSample "x" v) rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    change c ∈ [binomialLogMonomialDomain] at hc
    obtain rfl := List.mem_singleton.mp hc
    right; right
    norm_num [binomialLogMonomialDomain, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, DefinedWithPowers, evalWithPowers, binomialMonomialSample, FieldInterpretation.complex]
  · have hpos : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hpos] with v hv
    norm_num [rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain, rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting, binomialMonomialSample, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_one, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, PrincipalDomain.complex, hv]

theorem rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_instance_real :
    (∀ c ∈ rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.conditions, ConditionHoldsWithPowers .real .real binomialMonomialSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update binomialMonomialSample "x" v) rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    change c ∈ [binomialLogMonomialDomain] at hc
    obtain rfl := List.mem_singleton.mp hc
    right; right
    norm_num [binomialLogMonomialDomain, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, DefinedWithPowers, evalWithPowers, binomialMonomialSample, FieldInterpretation.real]
  · have hpos : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hpos] with v hv
    norm_num [rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain, rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting, binomialMonomialSample, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_one, hv]

theorem rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain_instance_complex :
    (∀ c ∈ rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex binomialMonomialSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.varyingVariables (Function.update binomialMonomialSample "x" v) rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    change c ∈ [binomialLogMonomialDomain] at hc
    obtain rfl := List.mem_singleton.mp hc
    right; right
    norm_num [binomialLogMonomialDomain, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      HasValueOffCuts, DefinedWithPowers, evalWithPowers, binomialMonomialSample, FieldInterpretation.complex]
  · have hpos : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hpos] with v hv
    norm_num [rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewritingWithMonomialDomain, rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting, binomialMonomialSample, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_one, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, PrincipalDomain.complex, hv]

end OSR.Rubi
