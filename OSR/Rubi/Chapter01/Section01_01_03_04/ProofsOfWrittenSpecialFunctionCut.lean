module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRule074
import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

/-! # A regular binomial source on the cut of the written primitive

At the witness, `a = -1` and `b = n = 2`, so the moving base is positive
near `x = 1` although the special-function argument is `2`. The order
`p = -1` cannot make the series terminate. This is a refutation of the
registered head's value domain, not of every possible continuation across
the cut and not a derivative counterexample. -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- Numerically stated selectors of the printed rule. -/
def rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten : CalculusRule :=
  { rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm with
    id := rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.id ++ "AsWritten"
    offCutReal := []
    offCutComplex := []
    conditions := rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.conditions.take 5 }

noncomputable def rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten.heads : List HeadSemantics :=
  rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.heads

private def cutSample {𝕜 : Type} [One 𝕜] [OfNat 𝕜 2] [Neg 𝕜] (s : String) : 𝕜 :=
  if s = "a" || s = "p" then -1 else if s = "b" || s = "n" || s = "m" then 2 else 1

private theorem half_not_int {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (j : ℤ) : (1 / 2 : 𝕜) ≠ j := by
  intro h
  have hj : ((2 * j : ℤ) : 𝕜) = ((1 : ℤ) : 𝕜) := by push_cast; rw [← h]; ring
  have := Int.cast_injective hj
  omega

private theorem neg_half_not_int {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] (j : ℤ) : -(1 / 2 : 𝕜) ≠ j := by
  intro h
  apply half_not_int (𝕜 := 𝕜) (-j)
  push_cast
  linear_combination -h

private theorem not_nonpositive_of_pos_real {a : ℝ} (ha : 0 < a) : ¬ IsNonpositiveInteger a := by
  rintro ⟨j, hj⟩
  rw [hj] at ha
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem not_nonpositive_of_re_pos {a : ℂ} (ha : 0 < a.re) : ¬ IsNonpositiveInteger a := by
  rintro ⟨j, hj⟩
  rw [hj, Complex.neg_re, Complex.natCast_re] at ha
  linarith [Nat.cast_nonneg (α := ℝ) j]

local macro "cutReal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm, cutSample,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, Expr.closed, Function.update,
    AppellF1Domain, Real.rpow_two, Real.rpow_neg_one, not_nonpositive_of_pos_real, half_not_int, neg_half_not_int])

local macro "cutComplex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm, cutSample,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, intValue?_eq_some_iff, Function.update,
    AppellF1Domain, Complex.cpow_ofNat, Complex.cpow_neg_one, not_nonpositive_of_re_pos, half_not_int, neg_half_not_int])

/-- At `x=1` the source bases are positive, but the first special-function
argument is `2`, on the cut, and its upper order is `1`, so it does not terminate. -/
theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten_not_holds_real :
    ¬ rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hd := (AppellF1DerivativeLaws.real (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.heads]) hE).dom
  simp only [FieldInterpretation.withHeadInterpretation] at hd
  let R := rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten
  refine not_holdsOnDomain_of_closed_form_undefined (r := R) rfl cutSample (1 : ℝ) ?_ ?_ ?_ (h.2 E hE)
  · cutReal [R]
  · have h0 : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds (by norm_num)
    have h1 : ∀ᶠ v : ℝ in 𝓝 1, 0 < -1 + 2 * v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => -1 + 2 * v ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h0, h1] with v hv hb
    cutReal [R, hv, hb, show 0 < 1 + v ^ 2 by positivity]
  · cutReal [R, hd]

/-- At `x=1` the source bases are positive, but the first special-function
argument is `2`, on the cut, and its upper order is `1`, so it does not terminate. -/
theorem rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hd := (AppellF1DerivativeLaws.complex (by simp [rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten.heads, rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedForm.heads]) hE).dom
  simp only [FieldInterpretation.withHeadInterpretation] at hd
  let R := rubi01_01_03_04Rule074XPowerTimesTwoBinomialPowersClosedFormAsWritten
  refine not_holdsOnDomain_of_closed_form_undefined (r := R) rfl cutSample (1 : ℂ) ?_ ?_ ?_ (h.2 E hE).2.2
  · cutComplex [R]
  · have h0 : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff])
    have h1 : ∀ᶠ v : ℂ in 𝓝 1, -1 + 2 * v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => -1 + 2 * v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h2 : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h0, h1, h2] with v hv hb hc
    cutComplex [R, hv, hb, hc]
  · cutComplex [R, hd, Complex.mem_slitPlane_iff]

end OSR.Rubi
