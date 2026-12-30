module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedLocallyConstantFactor
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.BranchCuts
import OSR.FractionalPower.WithExt

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def unitInterceptHeads : HeadInterpretation ℂ := { HeadInterpretation.none with
  fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private def unitInterceptEnv (s : String) : ℂ :=
  if s = "c" then 0 else if s = "e" then 1 / 2 else 1

/-- Keep the printed selectors, before testing the written constant divisor. -/
def rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted : CalculusRule :=
  { rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting with
    id := "integration.rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted"
    conditions := .nint (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) ::
      rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting.conditions.take 3
    offCutComplex := [] }

def rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.heads : List HeadSemantics := []

local macro "intercept_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting, unitInterceptHeads, unitInterceptEnv,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, Expr.args, Expr.closed, Expr.variesWith, Expr.varList, Function.update,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, assignmentWithIntegralValues,
    intValue?_eq_some_iff, Complex.cpow_neg_one, Complex.cpow_ofNat])

/-- At `a=b=d=p=n=x=1`, `c=0`, `e=1/2`, and `u=1`, the source is regular but
its written result contains division by `1-a²=0`. -/
theorem rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted_not_holds_complex :
    ¬ rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.heads .complex := by
  intro h
  have hr := (h.2 unitInterceptHeads (by simp [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.heads, HeadInterpretation.Admits])).2.2
  change rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.HoldsOnDomain _ _ _ _ rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted.body at hr
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted) rfl ?_ unitInterceptEnv 1 ?_ ?_ ?_ hr
  · intro j hj
    simp only [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting, List.mem_singleton] at hj
    subst j; rfl
  · intro c hc
    simp only [rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingAsPrinted, rubi07_03_06Rule086FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      intercept_simp [Complex.div_re, Complex.div_im, ← one_div, one_half_ne_int]
  · have hnear (f : ℂ → ℂ) (hf : ContinuousAt f 1) (h1 : f 1 ∈ Complex.slitPlane) :
        ∀ᶠ v in 𝓝 (1 : ℂ), f v ∈ Complex.slitPlane :=
      hf.eventually (Complex.isOpen_slitPlane.mem_nhds h1)
    have hp := hnear (fun v => v + (1 / 2 : ℂ) * v ^ 2) (by fun_prop)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.add_re])
    have ha := hnear (fun v => 1 + v) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
    have hi : ContinuousAt (fun v : ℂ => (1 + v)⁻¹) 1 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    have hm := hnear (fun v => 1 - (1 + v)⁻¹) (continuousAt_const.sub hi)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.inv_re, Complex.normSq])
    have hn := hnear (fun v => 1 + (1 + v)⁻¹) (continuousAt_const.add hi)
      (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.inv_re, Complex.normSq])
    filter_upwards [hp, ha, hm, hn] with v hv ha hm hn
    intercept_simp [hv, ha, hm, hn, Complex.slitPlane_ne_zero ha]
  · intro Φ
    intercept_simp [Complex.zero_re]

end OSR.Rubi
