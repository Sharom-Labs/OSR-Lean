module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules015To099
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The four printed residual-constant reductions

With `p=1,n=1,n2=2,q=-2`, use `m=2` in the positive and `m=-1`
in the negative order rules, so the written remainder is zero.
The evaluation-root witness has `a=-1,b=0,c=d=e=1,x=2` and
only makes a *positive integral power* of a constant zero. That
failure is the zero-power convention, not a false derivative.
The independent stationary-scale witness makes a literal divisor
zero even with ordinary positive integral powers at zero.
-/

namespace OSR.Rubi.FourWrittenResidualConstantRules

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

abbrev r15 := rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction
abbrev r16 := rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction
abbrev r17 := rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction
abbrev r18 := rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction
abbrev v := Expr.var
abbrev z := Expr.int
abbrev m := Expr.app2 .mul
abbrev s := Expr.app2 .add
abbrev disc := s (.pow (v "b") (z 2)) (m (m (z (-4)) (v "a")) (v "c"))
abbrev twice := Condition.eq (v "n2") (m (z 2) (v "n"))
abbrev posInt (k : String) : List Condition := [.int (v k), .gt (v k) (z 0)]
abbrev bounds (neg : Bool) : List Condition :=
  posInt "n" ++ posInt "p" ++ [.int (v "q"), .gt (z (-1)) (v "q"), .int (v "m"),
    if neg then .gt (z 0) (v "m") else .gt (v "m") (z 0)]

def translated (neg tri : Bool) : CalculusRule := if neg then (if tri then r17 else r18) else (if tri then r15 else r16)

def asPrinted (neg tri : Bool) : CalculusRule :=
  let r := translated neg tri
  {r with id := r.id ++ "AsPrinted", conditions := r.conditions.take 4 ++ [twice] ++
    (if tri then [.ne disc (z 0)] else []) ++ bounds neg}

/-- Here `r` reads the exact remainder for both witnesses (their divisor is one). -/
def withZeroRemainder {K : Type} [Zero K] : HeadInterpretation K :=
  {HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True}

private def sample {K : Type*} [Field K] (neg stationary : Bool) (k : String) : K :=
  if k = "n2" then 2 else if k = "m" then (if neg then -1 else 2) else if k = "q" then -2
  else if k = "b" then 0 else if k = "a" then (if stationary then 1 else -1)
  else if k = "e" then (if stationary then 0 else 1) else 1

local macro "read_residual_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, asPrinted, translated, r15, r16, r17, r18, List.take,
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction,
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction,
    bounds, posInt, twice, disc, v, z, m, s, withZeroRemainder, sample, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_natCast, Real.rpow_intCast, Real.rpow_neg_one, Expr.closed, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
    Function.update, List.lookup])

local macro "read_residual_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  norm_num [$ts,*, *, asPrinted, translated, r15, r16, r17, r18, List.take,
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction,
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction,
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction,
    bounds, posInt, twice, disc, v, z, m, s, withZeroRemainder, sample, assignmentWithIntegralValues,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, intValue?_eq_some_iff, Function.update, Complex.cpow_natCast,
    Complex.cpow_intCast, Complex.cpow_neg_one, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    Expr.closed, PrincipalDomain.complex, List.lookup])

private theorem real_domain : ∀ᶠ x : ℝ in 𝓝 2, 0 < x ∧ 0 < 1+x ∧ 0 < -1+x^2 := by
  filter_upwards [Ioi_mem_nhds (by norm_num : (1:ℝ) < 2)] with x hx
  change 1 < x at hx
  exact ⟨by linarith, by linarith, by nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < x+1 by linarith)]⟩

private theorem complex_domain : ∀ᶠ x : ℂ in 𝓝 2,
    x ∈ Complex.slitPlane ∧ 1+x ∈ Complex.slitPlane ∧ -1+x^2 ∈ Complex.slitPlane ∧ 1+x^2 ∈ Complex.slitPlane := by
  have h (f : ℂ → ℂ) (hf : ContinuousAt f 2) (hp : f 2 ∈ Complex.slitPlane) :
      ∀ᶠ x in 𝓝 (2:ℂ), f x ∈ Complex.slitPlane := hf.eventually (Complex.isOpen_slitPlane.mem_nhds hp)
  refine (h id (by fun_prop) (by norm_num [id, Complex.mem_slitPlane_iff])).and
    ((h (fun x => 1+x) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])).and
    ((h (fun x => -1+x^2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])).and
     (h (fun x => 1+x^2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff]))))

theorem as_printed_not_holds_real (neg tri stationary : Bool) :
    ¬ (asPrinted neg tri).HoldsForAllExponentsWithHeads [] .real := by
  intro h
  let E : HeadInterpretation ℝ := withZeroRemainder
  have hOn := h.2 E (by simp [HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted neg tri)
    (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E)
    (D := DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (C := ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (by cases neg <;> cases tri <;> rfl) (by cases neg <;> cases tri <;> decide)
    (sample neg stationary) 2 ?_ ?_ ?_ ?_
  · have hm : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    have hm₂ : ∃ k : ℤ, (2 : ℝ) = k := ⟨2, by norm_num⟩
    have hq : ∃ k : ℤ, (-2 : ℝ) = k := ⟨-2, by norm_num⟩
    cases neg <;> cases tri <;> cases stationary <;> read_residual_real [E, hm, hm₂, hq]
  · filter_upwards [real_domain] with x hx
    obtain ⟨h1, h2, h3⟩ := hx
    have h4 : 0 < 1+x^2 := by positivity
    cases neg <;> cases tri <;> cases stationary <;> read_residual_real [E, h1, h2, h3, h4]
  · intro Φ
    cases neg <;> cases tri <;> cases stationary <;> read_residual_real [E]
  · cases neg <;> cases tri <;> exact hOn

theorem as_printed_not_holds_complex (neg tri stationary : Bool) :
    ¬ (asPrinted neg tri).HoldsForAllExponentsWithHeads [] .complex := by
  intro h
  let E : HeadInterpretation ℂ := withZeroRemainder
  have hOn := (h.2 E (by simp [HeadInterpretation.Admits])).2.2
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted neg tri)
    (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E)
    (D := HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex (asPrinted neg tri).varyingVariables)
    (C := ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex)
    (by cases neg <;> cases tri <;> rfl) (by cases neg <;> cases tri <;> decide)
    (sample neg stationary) 2 ?_ ?_ ?_ ?_
  · have hq : ∃ k : ℤ, (-2 : ℂ) = k := ⟨-2, by norm_num⟩
    have hm : ∃ k : ℤ, (-1 : ℂ) = k := ⟨-1, by norm_num⟩
    have hm₂ : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    cases neg <;> cases tri <;> cases stationary <;> read_residual_complex [E, hq, hm, hm₂]
  · filter_upwards [complex_domain] with x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have hn1 := Complex.slitPlane_ne_zero h1
    have hn2 := Complex.slitPlane_ne_zero h2
    have hn3 := Complex.slitPlane_ne_zero h3
    have hn4 := Complex.slitPlane_ne_zero h4
    have hI1 : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hI2 : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hI3 : ∃ k : ℤ, (-1 : ℂ) = k := ⟨-1, by norm_num⟩
    have hI4 : ∃ k : ℤ, (-2 : ℂ) = k := ⟨-2, by norm_num⟩
    cases neg <;> cases tri <;> cases stationary <;> read_residual_complex [E, hI1, hI2, hI3, hI4]
  · intro Φ
    cases neg <;> cases tri <;> cases stationary <;> read_residual_complex [E]
  · cases neg <;> cases tri <;> exact hOn

end OSR.Rubi.FourWrittenResidualConstantRules
