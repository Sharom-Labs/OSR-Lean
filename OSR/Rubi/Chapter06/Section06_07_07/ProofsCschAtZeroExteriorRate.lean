module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! The printed integer-order selector can give zero exterior exponential rate. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def cschZeroRateSample {K : Type} [OfNat K 1] [OfNat K 0] [OfNat K 2] [Neg K]
    (F : K) (s : String) : K := if s = "F" then F else if s = "n" then -2 else if s = "a" then 0 else 1

/-- The release rule imposes only an integer order after the independence tests. -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted : CalculusRule :=
  { rubi06_07_07Rule022ExpTimesCschPowerClosedForm with
    id := rubi06_07_07Rule022ExpTimesCschPowerClosedForm.id ++ "AsPrinted"
    conditions := [.int (.var "n")] }

noncomputable def rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads

local macro "zero_csch_rate" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, cschZeroRateSample, rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted,
    rubi06_07_07Rule022ExpTimesCschPowerClosedForm, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, FieldInterpretation.complex,
    PowerExtension.realWithHeads, PowerExtension.complexWithHeads, PowerExtension.real, PowerExtension.complex,
    Function.update, intValue?_eq_some_iff, Real.log_exp, Complex.log_exp, Complex.cpow_def_of_ne_zero])

/-- At `F=exp(2),n=-2,a=0,b=c=d=e=1`, the divisor vanishes on a regular real source. -/
theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads
      rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  change rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.HoldsOnDomain _ _ _ _ _ at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted)
    rfl (cschZeroRateSample (Real.exp 2)) 0 ?_ ?_ ?_ hr
  · intro c hc
    simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
    subst c
    zero_csch_rate [show ∃ k : ℤ, (-2 : ℝ) = k from ⟨-2, by norm_num⟩]
  · have f : Continuous (fun v : ℝ => Real.sinh (1 + v)) := by fun_prop
    filter_upwards [f.continuousAt.eventually (lt_mem_nhds (show 0 < Real.sinh (1 + (0 : ℝ)) by positivity))] with v hv
    have hz : 1 + v ≠ 0 := by intro h; simp [h] at hv
    zero_csch_rate [Real.exp_pos, RealFunctions.csch, hv, hz]
  · zero_csch_rate [Real.exp_pos, Real.rpow_neg_one]

/-- The same zero divisor occurs on a regular complex source neighborhood. -/
theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads
      rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted.HoldsOnDomain _ _ _ _ _ at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted)
    rfl (cschZeroRateSample (Complex.exp 2)) 0 ?_ ?_ ?_ hr
  · intro c hc
    simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAsPrinted] at hc
    subst c
    zero_csch_rate [show ∃ k : ℤ, (-2 : ℂ) = k from ⟨-2, by norm_num⟩]
  · have f : Continuous (fun v : ℂ => Complex.sinh (1 + v)) := by fun_prop
    have h0 : Complex.sinh (1 + (0 : ℂ)) ≠ 0 := by
      have hs : Complex.sinh (1 + (0 : ℂ)) = (Real.sinh 1 : ℂ) := by norm_num [Complex.ofReal_sinh]
      rw [hs]
      exact_mod_cast (show Real.sinh 1 ≠ 0 from (by positivity : 0 < Real.sinh 1).ne')
    filter_upwards [f.continuousAt.eventually_ne h0] with v hv
    zero_csch_rate [hv, ComplexFunctions.csch, Complex.mem_slitPlane_iff, Complex.exp_ofReal_re, Real.exp_pos]
    exact .inr ⟨-2, by norm_num⟩
  · have hlog : Complex.log (Complex.exp 2) = 2 := Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_pos.le)
    zero_csch_rate [hlog, Complex.cpow_neg_one]

end OSR.Rubi
