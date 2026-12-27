module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LogarithmParts

@[expose] public noncomputable section

/-! # Integrating a logarithm power with a constant binomial-log factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def binomialLogFactorArgument : Expr :=
  let u := Expr.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))
  .app2 .mul (.var "c") (.pow u (.var "p"))

def binomialLogFactorMonomial : Expr := .app2 .mul (.var "f") (.pow (.var "x") (.var "q"))

def binomialLogFactorIsConstant : Condition :=
  .eq (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.int 0)

def rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog : CalculusRule :=
  { rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction with
    id := "integration.rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog"
    shape := .antideriv
    result := .app2 .mul (.app2 .mul
      (.pow (.app1 .ln binomialLogFactorMonomial) (.app2 .add (.var "m") (.int 1)))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln binomialLogFactorArgument))))
      (.pow (.app2 .mul (.var "q") (.app2 .add (.var "m") (.int 1))) (.int (-1)))
    conditions := [.ne (.var "q") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), binomialLogFactorIsConstant]
    integrals := []
    offCutComplex := [binomialLogFactorMonomial]
    description := "Integrate the monomial logarithm power with a constant binomial-log factor" }

def rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog.heads : List HeadSemantics := []

private theorem binomial_log_factor_constant (a b c d e n p : ℂ)
    (h : ((b = 0 ∨ e = 0) ∨ n = 0) ∨ p = 0) (v t : ℂ) :
    a + b * Complex.log (c * (d + e * v ^ n) ^ p) =
      a + b * Complex.log (c * (d + e * t ^ n) ^ p) := by
  rcases h with ((hb | he) | hn) | hp <;> simp [*]

theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog_holds_complex :
    rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog.HoldsForAllExponentsWithHeads
      rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env cs t hF arg ha => ?_
    obtain rfl := List.mem_singleton.1 ha
    have hq : env "q" ≠ 0 := ne_zero_of_conditionHoldsWithPowers cs "q" List.mem_cons_self
    have hf : env "f" ≠ 0 := left_ne_zero_of_mul hF.self_of_nhds.1.1.1.2
    have hPow : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "q") :=
      hF.mono fun _ h => h.1.1.1.1.2.2.2.resolve_left (by simp [Expr.closed])
    exact ⟨hF.mono fun _ h => h.1.1.1.1,
      (((HasNonzeroDerivativeNear.var t).pow hq hPow).const_mul hf).congr fun v => by
        simp [binomialLogFactorMonomial, evalWithPowers, PowerExtension.complexWithHeads]⟩
  · change AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog.conditions
      (undefinedOnBranchCutsOf rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.body [binomialLogFactorMonomial]) rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog.result
    intro env hc t hF
    simp only [evalWithPowers_undefinedOnBranchCutsOf]
    have hF' := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex
      rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction.body [binomialLogFactorMonomial]).1 hv
    have hS := (hF'.self_of_nhds.2 _ List.mem_cons_self).2
    have hB := hF'.mono fun _ hv => hv.1
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog,
      rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction, binomialLogFactorIsConstant,
      binomialLogFactorMonomial, binomialLogFactorArgument, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, K.pow_neg_one] at hc hB hS ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
    obtain ⟨hq, hm, hC⟩ := hc
    obtain ⟨⟨⟨⟨hX, hL⟩, hP⟩, ⟨hN, hM⟩, hBin⟩, hInv⟩ := hB
    have hP' := hP.mono fun v hv => K.defined_of_eq_add_int 1 hv (by push_cast; ring : m + 1 = m + (1 : ℤ))
    refine ⟨by tauto, ?_⟩
    have hL' := (Complex.hasDerivAt_log hS).comp t ((K.hasDerivAt_pow_div hX.self_of_nhds).const_mul f)
    have h := K.hasDerivAt_comp_div (f := fun v => Complex.log (f * v ^ q)) hP'.self_of_nhds hL'
    have hShift := K.pow_add_one m (K.ne_zero _ _ hP.self_of_nhds)
    have ht0 := K.ne_zero _ _ hX.self_of_nhds
    refine hasDerivAt_congr_of_forall_eq ((h.mul_const (a + b * Complex.log (c * (d + e * t ^ n) ^ p))).mul_const (q * (m + 1))⁻¹)
      (fun v => ?_) ?_
    · simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads]
      rw [binomial_log_factor_constant a b c d e n p hC v t, mul_inv_rev]
    · have hl0 : Complex.log (f * t ^ q) ≠ 0 := K.ne_zero _ _ hP.self_of_nhds
      have hfq : f * t ^ q ≠ 0 := Complex.slitPlane_ne_zero hS
      have hf := left_ne_zero_of_mul hfq
      have hpw := right_ne_zero_of_mul hfq
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads] at hShift ⊢
      rw [hShift]
      field_simp [hl0, hf, hpw, ht0, hq, hm]

def constantBinomialLogSample (k : String) : ℂ :=
  if k = "n" ∨ k = "d" ∨ k = "a" then 0 else if k = "c" then -1 else if k = "f" then 2 else 1

/-- The binomial logarithm can be constant on the negative real cut. -/
theorem rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog_instance :
    let r := rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex constantBinomialLogSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update constantBinomialLogSample "x" 1)
      (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  have hS : (2 : ℂ) ∈ Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hN : Complex.log 2 ≠ 0 := by
    intro h
    have he := Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)
    rw [h, Complex.exp_zero] at he
    norm_num at he
  norm_num [rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReductionConstantBinomialLog,
    rubi03_04Rule037PowerOfLogOfXPowerTimesLinearInLogOfBinomialPowerOverXReduction,
    constantBinomialLogSample, binomialLogFactorIsConstant, binomialLogFactorMonomial, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, undefinedOnBranchCutsOf, Expr.closed, FieldInterpretation.complex,
    PowerExtension.complex, intValue?_eq_some_iff, hS, hN]
  exact Or.inr ⟨1, by norm_num⟩

end OSR.Rubi
