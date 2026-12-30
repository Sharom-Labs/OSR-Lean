module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules008To009
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.UndefinedWrittenResult

/-! # The Gauss argument can cross its cut at a regular source

Both complementary-order formulas use the same Gauss argument. At
`x = 1` with `b = -4`, `p = q = -1`, and all other parameters one,
it is `5/2`, and neither upper order terminates the series. Both
source factors are nonzero near the witness. -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The written selectors, without added nonzero conditions on parameters. -/
def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten : CalculusRule :=
  { rubi01_01_03_03Rule008TwoBinomialPowersClosedForm with
    id := rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.id ++ "AsWritten"
    conditions := rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.conditions.take 4 }

noncomputable def rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten.heads : List HeadSemantics :=
  rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads

/-- The written selectors, without added nonzero conditions on parameters. -/
def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten : CalculusRule :=
  { rubi01_01_03_03Rule009TwoBinomialPowersClosedForm with
    id := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.id ++ "AsWritten"
    conditions := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions.take 2 }

noncomputable def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten.heads : List HeadSemantics :=
  rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads

private def cutSample (s : String) : ℝ :=
  if s = "b" then -4 else if s = "p" || s = "q" then -1 else 1

private theorem not_nonpositive_of_pos_real {a : ℝ} (ha : 0 < a) : ¬ IsNonpositiveInteger a := by
  rintro ⟨j, hj⟩
  rw [hj] at ha
  linarith [Nat.cast_nonneg (α := ℝ) j]

local macro "cutReal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, cutSample,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, Expr.closed, Function.update,
    Hypergeometric2F1Domain, Real.rpow_neg_one, not_nonpositive_of_pos_real])

private theorem regular_source_near_cut :
    ∀ᶠ v : ℝ in 𝓝 1, (1 + -(4 * v) ≠ 0) ∧ 0 < v := by
  have hb : ∀ᶠ v : ℝ in 𝓝 1, 1 + -(4 * v) ≠ 0 :=
    (show ContinuousAt (fun v : ℝ => 1 + -(4 * v)) 1 by fun_prop).eventually_ne (by norm_num)
  exact hb.and (lt_mem_nhds (by norm_num))

/-- At `x=1` the source bases are nonzero, but the Gauss argument is `5/2`. -/
theorem rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten_not_holds_real :
    ¬ rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hd := (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten.heads, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm.heads]) hE).dom
  simp only [FieldInterpretation.withHeadInterpretation] at hd
  let R := rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten
  refine not_holdsOnDomain_of_closed_form_undefined (r := R) rfl cutSample (1 : ℝ) ?_ ?_ ?_ (h.2 E hE)
  · cutReal [R, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm]
  · filter_upwards [regular_source_near_cut] with v ⟨hv, hx⟩
    cutReal [R, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, hx]
    exact Or.inr ⟨hv, -1, by norm_num⟩
  · cutReal [R, rubi01_01_03_03Rule008TwoBinomialPowersClosedFormAsWritten, rubi01_01_03_03Rule008TwoBinomialPowersClosedForm, hd]

/-- At `x=1` the source bases are nonzero, but the Gauss argument is `5/2`. -/
theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten_not_holds_real :
    ¬ rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hd := (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten.heads, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads]) hE).dom
  simp only [FieldInterpretation.withHeadInterpretation] at hd
  let R := rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten
  refine not_holdsOnDomain_of_closed_form_undefined (r := R) rfl cutSample (1 : ℝ) ?_ ?_ ?_ (h.2 E hE)
  · cutReal [R, rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm]
  · filter_upwards [regular_source_near_cut] with v ⟨hv, hx⟩
    cutReal [R, rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, hx]
    exact Or.inr ⟨hv, -1, by norm_num⟩
  · cutReal [R, rubi01_01_03_03Rule009TwoBinomialPowersClosedFormAsWritten, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, hd]

end OSR.Rubi
