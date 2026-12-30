module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
import OSR.Rubi.Chapter03.Section03_05.ProofsRules001To032OfLogOfFunction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_05.ProofsRules006To010OfPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.LogarithmCutValues

@[expose] public noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def rationalCutHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"rubi1", "PolyQ"⟩, Heads.isPolynomialMeaning),
      (⟨"calculus1", "diff"⟩, Heads.derivativeMeaning)] with
    fn := fun f args => if f = "P" then args.headD 0 else 1
    fnDefined := fun _ _ => True }

private def rationalCutEnv (s : String) : ℂ :=
  if s = "d" then 3 else if s = "m" then 0 else 1

private theorem one_add_log_ne_zero_of_re_neg {v : ℂ} (hv : v.re < 0) : 1 + Complex.log v ≠ 0 := by
  have h₀ : v ≠ 0 := by rintro rfl; norm_num at hv
  intro h
  have he := Complex.exp_log h₀
  have hlog : Complex.log v = -1 := eq_neg_of_add_eq_zero_right h
  have he' := congrArg Complex.re he
  rw [hlog] at he'
  norm_num [Complex.exp_re] at he'
  linarith [Real.exp_pos (-1)]

private theorem rational_log_reduction_not_holds_of_jump (r : CalculusRule) (hs : r.shape = .antiderivRec)
    (hx : r.x = "x") (hints : r.integrals = [("I1", r.integrals[0]!.2)]) (hcut : r.offCutComplex = []) (hex : r.excluded = []) (heads : List HeadSemantics)
    (ha : rationalCutHeads.Admits HeadSemantics.complex heads)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues
      (FieldInterpretation.complex.withHeadInterpretation rationalCutHeads) (PowerExtension.complexWithHeads rationalCutHeads)
      .complex rationalCutEnv c)
    (hF : ∀ᶠ v : ℂ in 𝓝 (-1), HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation rationalCutHeads)
      (PowerExtension.complexWithHeads rationalCutHeads) .complex r.varyingVariables (Function.update rationalCutEnv "x" v) r.body)
    (Ψ : ℂ → ℂ → ℂ)
    (hΨ : ContinuousAt (fun p : ℂ × ℂ => Ψ p.1 p.2) (-1, -(Real.pi * Complex.I)))
    (hne : Ψ (-1) (Real.pi * Complex.I) ≠ Ψ (-1) (-(Real.pi * Complex.I)))
    (B : ℂ) (hB : ∀ (v : ℂ) (Φ : String → ℂ → ℂ),
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation rationalCutHeads) (PowerExtension.complexWithHeads rationalCutHeads)
        (assignmentWithIntegralValues rationalCutEnv (r.integrals.map Prod.fst) Φ "x" v) r.result =
      Ψ v (Complex.log v) + B * Φ "I1" v) : ¬ r.HoldsForAllExponentsWithHeads heads .complex := by
  intro h
  have hh := (h.2 rationalCutHeads ha).2.2
  simp only [hcut, hex, undefinedOnBranchCutsOf, undefinedAtZerosOf, CalculusRule.HoldsOnDomain, hs, hx] at hh
  let Φ (k : String) (v : ℂ) := v * ((r.integrals.lookup k).map
    (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation rationalCutHeads)
      (PowerExtension.complexWithHeads rationalCutHeads) (Function.update rationalCutEnv "x" (-1)))).getD 0
  have hΦ : ∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation rationalCutHeads)
        (PowerExtension.complexWithHeads rationalCutHeads) (Function.update rationalCutEnv "x" (-1)) i.2) (-1) := by
    intro i hi
    rw [hints] at hi
    obtain rfl := List.mem_singleton.mp hi
    have hl : r.integrals.lookup "I1" = some r.integrals[0]!.2 := by
      conv_lhs => rw [hints]
      rfl
    simpa [Φ, hl] using hasDerivAt_mul_const (x := (-1 : ℂ))
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation rationalCutHeads)
        (PowerExtension.complexWithHeads rationalCutHeads) (Function.update rationalCutEnv "x" (-1)) r.integrals[0]!.2)
  have hn := ((hh _ hc (-1) hF).2 Φ hΦ).2.continuousAt
  have heq : (fun w => Ψ w (Complex.log w) + B * Φ "I1" w) = _ := funext fun w => (hB w Φ).symm
  rw [← heq] at hn
  exact not_continuousAt_comp_log_add_of_jump Ψ hΨ hne _ (by dsimp [Φ]; fun_prop) hn

/-- At `x = -1` with `P(x) = x` and `Q(x) = 1`, the written result jumps at the logarithm cut. -/
theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_not_holds_complex :
    ¬ rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.HoldsForAllExponentsWithHeads rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads .complex := by
  refine rational_log_reduction_not_holds_of_jump _ rfl rfl rfl rfl rfl _ ?_ ?_ ?_ (fun w l => w * (1 + l)) ?_ ?_ (-1) ?_
  · simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, rationalCutHeads, HeadInterpretation.Admits, HeadInterpretation.ofList,
      Heads.isPolynomial, Heads.derivative, lookupMeaning, HeadInterpretation.GivesMeaning, Heads.isPolynomialMeaning, Heads.derivativeMeaning]
  · norm_num [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, ConditionHoldsWithPrincipalValues, ArgumentsHaveValuesOffCuts,
      evalBodiesOffCuts, HasValueOffCuts, evalWithPowers, evalArgumentsWithPowers, Expr.args, rationalCutEnv, rationalCutHeads,
      HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
      FieldInterpretation.withHeadInterpretation]
    refine ⟨⟨?_, ⟨Polynomial.X, by simp⟩⟩, ?_, ⟨1, by simp⟩⟩ <;>
      exact ⟨⟨(0 : ℂ), by trivial⟩, trivial⟩
  · have hn : ∀ᶠ v : ℂ in 𝓝 (-1), v.re < 0 :=
      Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hn, eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hneg hv
    have hlog := one_add_log_ne_zero_of_re_neg hneg
    norm_num [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      PrincipalDomain.complex, PowerExtension.complexWithHeads, rationalCutEnv, rationalCutHeads, Function.update,
      HeadInterpretation.ofList, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      Expr.args, intValue?_eq_some_iff, evalWithPowers, evalArgumentsWithPowers, Complex.cpow_one,
      hv, hlog]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩

    simp [hi]
  · fun_prop
  · intro h
    norm_num at h
    have hp := congrArg Complex.im h
    norm_num at hp
    linarith [Real.pi_pos]
  · intro v Φ
    norm_num [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, rationalCutEnv, rationalCutHeads, HeadInterpretation.ofList,
      assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, Expr.args,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_one, Complex.cpow_zero]

/-- At `x = -1` with `P(x) = x` and `Q(x) = 1`, the written result jumps at the logarithm cut. -/
theorem rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction_not_holds_complex :
    ¬ rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads .complex := by
  refine rational_log_reduction_not_holds_of_jump _ rfl rfl rfl rfl rfl _ ?_ ?_ ?_ (fun w l => Complex.log (3 + w) * (1 + l)) ?_ ?_ (-1) ?_
  · simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads, rationalCutHeads, HeadInterpretation.Admits, HeadInterpretation.ofList,
      Heads.isPolynomial, Heads.derivative, lookupMeaning, HeadInterpretation.GivesMeaning, Heads.isPolynomialMeaning, Heads.derivativeMeaning]
  · norm_num [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, ConditionHoldsWithPrincipalValues, ArgumentsHaveValuesOffCuts,
      evalBodiesOffCuts, HasValueOffCuts, evalWithPowers, evalArgumentsWithPowers, Expr.args, rationalCutEnv, rationalCutHeads,
      HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
      FieldInterpretation.withHeadInterpretation]
    refine ⟨⟨?_, ⟨Polynomial.X, by simp⟩⟩, ?_, ⟨1, by simp⟩⟩ <;>
      exact ⟨⟨(0 : ℂ), by trivial⟩, trivial⟩
  · have hn : ∀ᶠ v : ℂ in 𝓝 (-1), v.re < 0 :=
      Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds (by norm_num))
    have hplus : ∀ᶠ v : ℂ in 𝓝 (-1), 3 + v ≠ 0 :=
      (show ContinuousAt (fun v : ℂ => 3 + v) (-1) by fun_prop).eventually_ne (by norm_num)
    filter_upwards [hn, hplus, eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hneg hplus hv
    have hlog := one_add_log_ne_zero_of_re_neg hneg
    norm_num [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      PrincipalDomain.complex, PowerExtension.complexWithHeads, rationalCutEnv, rationalCutHeads, Function.update,
      HeadInterpretation.ofList, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      Expr.args, intValue?_eq_some_iff, evalWithPowers, evalArgumentsWithPowers, Complex.cpow_one,
      hv, hplus, hlog]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩

    simp [hi]
  · exact ((continuousAt_clog (show (3 + (-1 : ℂ)) ∈ Complex.slitPlane by norm_num [Complex.slitPlane])).comp (f := fun q : ℂ × ℂ => 3 + q.1)
      (show ContinuousAt (fun q : ℂ × ℂ => 3 + q.1) (-1, -(Real.pi * Complex.I)) by fun_prop)).mul
      (show ContinuousAt (fun q : ℂ × ℂ => 1 + q.2) (-1, -(Real.pi * Complex.I)) by fun_prop)
  · intro h
    norm_num at h
    have hlog : Complex.log (2 : ℂ) ≠ 0 := by
      intro he
      have hl := Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)
      rw [he, Complex.exp_zero] at hl
      norm_num at hl
    have hk := h.resolve_right hlog
    have hp := congrArg Complex.im hk
    norm_num at hp
    linarith [Real.pi_pos]
  · intro v Φ
    norm_num [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, rationalCutEnv, rationalCutHeads, HeadInterpretation.ofList,
      assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, Expr.args,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_one, Complex.cpow_zero]

/-- At `x = -1` with `P(x) = x` and `Q(x) = 1`, the written result jumps at the logarithm cut. -/
theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction_not_holds_complex :
    ¬ rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.HoldsForAllExponentsWithHeads rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads .complex := by
  refine rational_log_reduction_not_holds_of_jump _ rfl rfl rfl rfl rfl _ ?_ ?_ ?_ (fun w l => (3 + w) * (1 + l)) ?_ ?_ (-1) ?_
  · simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, rationalCutHeads, HeadInterpretation.Admits, HeadInterpretation.ofList,
      Heads.isPolynomial, Heads.derivative, lookupMeaning, HeadInterpretation.GivesMeaning, Heads.isPolynomialMeaning, Heads.derivativeMeaning]
  · norm_num [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, ConditionHoldsWithPrincipalValues, ArgumentsHaveValuesOffCuts,
      evalBodiesOffCuts, HasValueOffCuts, evalWithPowers, evalArgumentsWithPowers, Expr.args, rationalCutEnv, rationalCutHeads,
      HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
      FieldInterpretation.withHeadInterpretation]
    refine ⟨⟨?_, ⟨Polynomial.X, by simp⟩⟩, ?_, ⟨1, by simp⟩⟩ <;>
      exact ⟨⟨(0 : ℂ), by trivial⟩, trivial⟩
  · have hn : ∀ᶠ v : ℂ in 𝓝 (-1), v.re < 0 :=
      Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds (by norm_num))
    have hplus : ∀ᶠ v : ℂ in 𝓝 (-1), 3 + v ≠ 0 :=
      (show ContinuousAt (fun v : ℂ => 3 + v) (-1) by fun_prop).eventually_ne (by norm_num)
    filter_upwards [hn, hplus, eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hneg hplus hv
    have hlog := one_add_log_ne_zero_of_re_neg hneg
    norm_num [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      PrincipalDomain.complex, PowerExtension.complexWithHeads, rationalCutEnv, rationalCutHeads, Function.update,
      HeadInterpretation.ofList, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      Expr.args, intValue?_eq_some_iff, evalWithPowers, evalArgumentsWithPowers, Complex.cpow_one,
      hv, hplus, hlog]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hz : ∃ k : ℤ, (0 : ℂ) = k := ⟨0, by norm_num⟩
    simp [hi, hz]
  · fun_prop
  · intro h
    norm_num at h
    have hp := congrArg Complex.im h
    norm_num at hp
    linarith [Real.pi_pos]
  · intro v Φ
    norm_num [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, rationalCutEnv, rationalCutHeads, HeadInterpretation.ofList,
      assignmentWithIntegralValues, evalWithPowers, evalArgumentsWithPowers, Expr.args,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_one, Complex.cpow_zero]

end OSR.Rubi
