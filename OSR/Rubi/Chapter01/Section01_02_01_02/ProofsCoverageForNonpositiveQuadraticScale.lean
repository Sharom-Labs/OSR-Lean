module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.CompletedSquarePower
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Power normalization at a zero written scale -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample
open OSR.Toolkit.CompletedSquarePower (squareBase tests quadratic_reduction)

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul

abbrev nonpositiveQuadraticScale : Expr := .int 4 *ₑ .var "a" +ₑ
  .int (-1) *ₑ .pow (.var "b") (.int 2) *ₑ .pow (.var "c") (.int (-1))

/-- The release admits a nonpositive scale and tests that four times the order is integral. -/
def rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting with
    id := rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.id ++ "AsWritten"
    conditions := [.ge (.int 0) nonpositiveQuadraticScale, .int (.int 4 *ₑ .var "p"),
      .ne (.var "b") (.int 0), .ne (.var "e") (.int 0), .ne (.var "p") (.int 0)]
    offCutComplex := [] }

/-- Complete the square inside the existing power, without rescaling that power. -/
def rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare : CalculusRule :=
  { rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting with
    id := rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting.id ++ "ByCompletingTheSquare"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", (.pow (.var "d" +ₑ .var "e" *ₑ .var "x") (.int (-1))) *ₑ
      (.pow (squareBase (.var "b")) (.var "p")))]
    offCutComplex := [] }

theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare_holds_real :
    rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (quadratic_reduction InterpretationLaws.real (p := .var "p") (by decide) rfl)

theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare_holds_complex :
    rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (quadratic_reduction InterpretationLaws.complex (p := .var "p") (by decide) rfl)

private def sample {K : Type} [Field K] (k : String) : K := if k = "b" then 2 else 1

private theorem real_source : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v^2 ∧ 0 < 1 + v :=
  ((show ContinuousAt (fun v : ℝ => 1 + 2*v + v^2) 0 by fun_prop).eventually
    (lt_mem_nhds (by norm_num))).and
  ((show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually
    (lt_mem_nhds (by norm_num)))

private theorem complex_source : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v^2 ∈ Complex.slitPlane ∧ 1 + v ≠ 0 :=
  ((show ContinuousAt (fun v : ℂ => 1 + 2*v + v^2) 0 by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp))).and
  ((show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually_ne (by simp))

local macro "read_real" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten, rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting, nonpositiveQuadraticScale, sample, CoverageReading.real,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    intValue?_eq_some_iff, List.head!, $hs,*])

local macro "read_complex" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten, rubi01_02_01_02Rule082QuadraticPowerOverLinearRewriting, nonpositiveQuadraticScale, sample, CoverageReading.complex,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, PrincipalDomain.complex,
    evalWithPowers, Complex.cpow_natCast, Complex.cpow_neg_one, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Function.update, intValue?_eq_some_iff, List.head!, $hs,*])

/-- The written tests allow the zero scale at `b = 2`; its inverse has no value. -/
theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten_not_holds_real : ¬ rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample 0 ?_ ?_
    r.integrals.head! (List.mem_cons_self ..) ?_
  · read_real [r]
  · filter_upwards [real_source] with v ⟨hq, hl⟩
    read_real [r, hq, hq.ne', hl.ne']
  · read_real [r]

/-- The same regular source and zero discriminant occur over `ℂ`. -/
theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten_not_holds_complex : ¬ rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample 0 ?_ ?_
    r.integrals.head! (List.mem_cons_self ..) ?_
  · read_complex [r]
  · filter_upwards [complex_source] with v ⟨hq, hl⟩
    read_complex [r, hq, Complex.slitPlane_ne_zero hq, hl]
  · read_complex [r]

/-- The written scale already requires `c ≠ 0`, including at zero discriminant. -/
theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten []
      [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare] .real := by
  refine ⟨by simp, ?_, ⟨.none, sample, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_real []
  · filter_upwards [real_source] with v ⟨hq, hl⟩
    read_real [hq, hq.ne', hl.ne']
  · intro E _ env t h
    refine ⟨rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare, by simp, ?_, h.2⟩
    intro g hg
    have hg' : g = CompletedSquareReciprocal.genuine := List.mem_singleton.1 hg
    subst g
    have hscale := h.1 _ List.mem_cons_self
    have hp := hscale.2.1.2.2.2.2
    have hc : env "c" ≠ 0 := by
      rcases hp with ⟨_, n, hn, hn0⟩ | hp
      · have hn' : n = -1 := by
          simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
            intValue?_eq_some_iff] using hn.symm
        exact hn0 (hn' ▸ by decide)
      · exact (PowerDerivativeLaws.realWithHeads E).ne_zero _ (-1) (by simpa [evalWithPowers] using hp)
    exact ⟨trivial, trivial, by simpa [evalWithPowers] using hc⟩

/-- The written scale already requires `c ≠ 0`, including at zero discriminant. -/
theorem rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingAsWritten []
      [rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare] .complex := by
  refine ⟨by simp, ?_, ⟨.none, sample, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_complex []
  · filter_upwards [complex_source] with v ⟨hq, hl⟩
    read_complex [hq, Complex.slitPlane_ne_zero hq, hl]
  · intro E _ env t h
    refine ⟨rubi01_02_01_02Rule082QuadraticPowerOverLinearRewritingByCompletingTheSquare, by simp, ?_, h.2⟩
    intro g hg
    have hg' : g = CompletedSquareReciprocal.genuine := List.mem_singleton.1 hg
    subst g
    have hscale := h.1 _ List.mem_cons_self
    have hp := hscale.2.1.2.2.2.2
    refine ⟨trivial, trivial, ?_⟩
    rcases hp with ⟨_, n, hn, hn0⟩ | hp
    · have hn' : n = -1 := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] using hn.symm
      simpa [evalWithPowers] using hn0 (show n < 0 by omega)
    · simpa [evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex] using hp

end OSR.Rubi
