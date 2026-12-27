module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.ConstantBinomialPowers
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Integrate a scalar times two constant binomial powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair : CalculusRule :=
  { rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair"
    shape := .antideriv
    conditions := [constantBinomialPowerCondition "b" "n" "m", constantBinomialPowerCondition "d" "j" "p"]
    result := .app2 .mul (.var "x") rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.body
    integrals := []
    offCutComplex := []
    description := "Integrate the constant product of two binomial powers" }

theorem rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_real : rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.real
  simp [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair, rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting, constantBinomialPowerCondition, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, -eventually_and] at hc hF ⊢
  have ht := hF.self_of_nhds
  have hQ := constant_binomial_power_derivative K hc.1 ht.1.1 ht.1.2
  have hP := constant_binomial_power_derivative K hc.2 ht.2.1 ht.2.2
  have h := (hasDerivAt_id' t).fun_mul ((hQ.const_mul (env "u")).fun_mul hP)
  exact ⟨hF, h.congr_deriv (by simp)⟩

theorem rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair_holds_complex : rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair, rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting, constantBinomialPowerCondition, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, -eventually_and] at hc hF ⊢
  have ht := hF.self_of_nhds
  have hQ := constant_binomial_power_derivative K hc.1 ht.1.1 ht.1.2
  have hP := constant_binomial_power_derivative K hc.2 ht.2.1 ht.2.2
  have h := (hasDerivAt_id' t).fun_mul ((hQ.const_mul (env "u")).fun_mul hP)
  exact ⟨hF, h.congr_deriv (by simp)⟩

def constantBinomialPairSample018 (k : String) : ℝ := if k = "n" ∨ k = "j" then 0 else 1

theorem rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair_instance :
    let r := rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real constantBinomialPairSample018 c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real constantBinomialPairSample018 r.body := by
  norm_num [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewritingConstantBinomialPair, rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting, constantBinomialPowerCondition, constantBinomialPairSample018, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Expr.closed, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.rpow_zero]

end OSR.Rubi
