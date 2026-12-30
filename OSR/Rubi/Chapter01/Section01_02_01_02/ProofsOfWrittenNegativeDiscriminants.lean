module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRule063AndVersion4_16Rules099To100
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsForHalfAffineSquareCoordinate
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Negative discriminants in written affine–quadratic formulas

A negative discriminant puts no restriction on the real source near a
positive value of the quadratic. Its square root still appears literally
in the displayed primitive or substitution coordinate.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

private theorem regular_sources : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t ∧ 0 < 1+t+t^2 :=
  ((show ContinuousAt (fun t : ℝ => 1+t) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
  ((show ContinuousAt (fun t : ℝ => 1+t+t^2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num)))

private noncomputable def sample_closed (s : String) : ℝ :=
  if s = "m" then -1/2 else if s = "p" then -3/4 else 1

local macro "read_closed" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm, sample_closed,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, $ts,*])

/-- All scalar coefficients are one, with `m = -1/2` and `p = -3/4`.
The balance and source hold at `0`, but the result takes a square root of `-3`. -/
theorem rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm.heads rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm
  apply not_holdsOnDomain_of_closed_form_undefined (r := r) rfl sample_closed 0
    (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E)
    ?_ ?_ ?_ (h.2 E hE)
  · read_closed [r]
  · filter_upwards [regular_sources] with t ⟨hl, hq⟩
    read_closed [r, hl, hl.ne', hq, hq.ne']
  · read_closed [r]

/-- Retain the printed substitution with the written half-order selector and matched coefficients. -/
def rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution with
    id := rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution.id ++ "AsWritten"
    conditions := [.eq (.pow (.var "m") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))),
      .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)]
    offCutComplex := [] }

private noncomputable def sample_subst (s : String) : ℝ := if s = "m" then 1/2 else 1

local macro "read_subst" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAsWritten, rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution, sample_subst,
    CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!, $ts,*])

/-- At `x = 0`, all coefficients one and order `1/2` give a regular source.
The coordinate contains the real square root of `-3` and has no value. -/
theorem rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAsWritten
  refine not_holdsOnDomain_of_substitution_auxiliary_undefined (r := r) rfl sample_subst 0 ?_ ?_
    r.integrals.head! (List.mem_cons_self ..) r.substs.head!.2 rfl ?_
  · read_subst [r]
  · filter_upwards [regular_sources] with t ⟨hl, hq⟩
    read_subst [r, hl, hl.ne', hq, hq.ne', (Real.sqrt_pos.2 hq).ne']
  · read_subst [r]

/-- Use the square root of the affine factor as the coordinate, not a root of the discriminant. -/
def rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot : CalculusRule :=
  HalfAffineSquareCharts.squareChart rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution true

theorem rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot_holds_real :
    rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot.HoldsForAllExponents .real :=
  half_affine_square_chart_holds rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution true rfl rfl rfl

/-- The matched slope is nonzero and the half-order affine power forces the coordinate to be positive. -/
theorem rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAsWritten [] [rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot] .real := by
  refine ⟨by simp, ?_, ⟨.none, sample_subst, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_subst []
  · filter_upwards [regular_sources] with t ⟨hl, hq⟩
    read_subst [hl, hl.ne', hq, hq.ne', (Real.sqrt_pos.2 hq).ne']
  · intro E _ env t h
    refine ⟨rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot, by simp, ?_, h.2⟩
    intro g hg
    simp only [rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot, HalfAffineSquareCharts.squareChart,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact h.1 _ (by simp [rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitutionAsWritten, HalfAffineSquareCharts.halfTest,
      HalfAffineSquareCharts.squareExpr, HalfAffineSquareCharts.mul, HalfAffineSquareCharts.pow,
      HalfAffineSquareCharts.inv, HalfAffineSquareCharts.v, HalfAffineSquareCharts.z])

end OSR.Rubi
