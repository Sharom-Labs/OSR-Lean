module

public import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRule012ThreeBinomialPowersExpansion -- shake: keep (older rule theorems are part of this layout entry)
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.UndefinedWrittenResult

/-! # Refutations at proportional binomials -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

/-- At `x = 1`, the source uses `(-2)^(-1)` and `(2i)^(-3/2)`.
The residual integral instead takes `(-2)^(-5/2)` on the cut of a varying base. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_not_holds_complex : ¬rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.HoldsForAllExponents .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "c" ∨ s = "d" then Complex.I else if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    exact ⟨⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.binomialPowerPPlusQTimesBinomialPowerR, Toolkit.powerOfBinomialInXPowerN]
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h2 : ∀ᶠ x in 𝓝 (1 : ℂ), 1 + x ∈ Complex.slitPlane :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h3 : ∀ᶠ x in 𝓝 (1 : ℂ), Complex.I + Complex.I * x ∈ Complex.slitPlane :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨⟨⟨h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inr
      ⟨fun h0 => Complex.slitPlane_ne_zero h (by linear_combination -h0), -1, by norm_num⟩⟩,
      h1.mono fun x h => Or.inl h, h3.mono fun x h => Or.inl h⟩, h1.mono fun x h => Or.inl h⟩
  have hK : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.quotientDByBPowerQ, Toolkit.binomialPowerPPlusQTimesBinomialPowerR, Toolkit.powerOfBinomialInXPowerN, Toolkit.quotientOfVariables, env, Complex.cpow_neg_one, Complex.mem_slitPlane_iff]
  have hI := ((h.reduction_at rfl env hK hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.binomialPowerPPlusQTimesBinomialPowerR, Toolkit.powerOfBinomialInXPowerN] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff])
    (Toolkit.not_intCast_of_not_dvd (-5) 2 (by norm_num) (by norm_num))

private theorem binomial_sample_real : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v := by
  have h : ContinuousAt (fun v : ℝ => 1 + v) 1 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem binomial_sample_complex :
    ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + v) 1 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff]))

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- Keep the release's original parameter tests and its unmodified result. -/
def rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted : CalculusRule :=
  { rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion with
    id := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m:2"
    conditions := [.ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted, FieldInterpretation.real]
  · filter_upwards [binomial_sample_real, lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv hx
    real_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted, hv, hx, hv.ne', (mul_pos hv hv).ne']
  · intro Φ
    real_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted, FieldInterpretation.real, PowerExtension.real]

/-- The source near one does not remove the printed determinant divisor. -/
theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (fun _ => 1) (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted]
  · filter_upwards [binomial_sample_complex, Complex.isOpen_slitPlane.mem_nhds (by simp : (1 : ℂ) ∈ Complex.slitPlane)] with v hv hx
    have hn := Complex.slitPlane_ne_zero hv
    complex_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted, hv, hx, hn, mul_ne_zero hn hn]
  · intro Φ
    complex_defined [r, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionAsPrinted]

end OSR.Rubi
