module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules058To068
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # The written exponential Gauss primitive at zero exterior rate -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def zeroRateSample (p : ℂ) (s : String) : ℂ :=
  if s = "p" then p else if s = "F" then 2 else if s = "c" then 0 else 1

private theorem half_not_intCast (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
  intro h
  have h' : (2 : ℂ) * (k : ℂ) = 1 := by rw [← h]; norm_num
  have hk : (2 : ℤ) * k = 1 := by exact_mod_cast h'
  omega

private theorem eventually_one_add_cpow_two_slit :
    ∀ᶠ v : ℂ in 𝓝 0, 1 + (2 : ℂ) ^ v ∈ Complex.slitPlane := by
  have hc : Continuous (fun v : ℂ => 1 + Complex.exp (Complex.log 2 * v)) := by fun_prop
  have hslit : (1 + Complex.exp (Complex.log 2 * 0) : ℂ) ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff]
  simpa only [Complex.cpow_def_of_ne_zero (show (2 : ℂ) ≠ 0 by norm_num), Complex.mem_slitPlane_iff] using
    hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)

local macro "zero_rate" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, zeroRateSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.args])

/-- The release order selector does not restrict the exterior exponential rate. -/
def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm with
    id := "integration.rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted"
    legacyId := none
    conditions := [.int (.var "p"), .gt (.int 0) (.var "p")]
    offCutComplex := [] }

def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads : List HeadSemantics := rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm.heads

/-- At `G=H=1` the written prefactor has zero divisor on a regular source interval. -/
theorem rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.body at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted) rfl (zeroRateSample (-1)) 0 ?_ ?_ ?_ hr
  · intro c hc
    simp only [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hi : ∃ k : ℤ, (-1 : ℂ) = ↑k := ⟨-1, by norm_num⟩
    rcases hc with rfl | rfl <;> zero_rate [hi]
  · filter_upwards [eventually_one_add_cpow_two_slit] with w hw
    zero_rate [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm, Complex.mem_slitPlane_iff, hw]
    exact Or.inl (by simpa [Complex.mem_slitPlane_iff] using hw)
  · zero_rate [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm]

/-- The release order selector does not restrict the exterior exponential rate. -/
def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm with
    id := "integration.rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted"
    legacyId := none
    conditions := [.nint (.var "p")]
    offCutComplex := [] }

def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads : List HeadSemantics := rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm.heads

/-- At `G=H=1` the written prefactor has zero divisor on a regular source interval. -/
theorem rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.body at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted) rfl (zeroRateSample (1 / 2)) 0 ?_ ?_ ?_ hr
  · intro c hc
    simp only [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, List.mem_singleton] at hc
    subst c
    zero_rate [half_not_intCast]
  · filter_upwards [eventually_one_add_cpow_two_slit] with w hw
    zero_rate [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm, Complex.mem_slitPlane_iff, hw]
    exact Or.inl (by simpa [Complex.mem_slitPlane_iff] using hw)
  · zero_rate [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm]

end OSR.Rubi
