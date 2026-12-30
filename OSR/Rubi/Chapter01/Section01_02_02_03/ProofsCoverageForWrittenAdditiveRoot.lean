module

public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsExpansionAtAdditiveRoot
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "ordinary" => rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion
local notation "atRoot" => rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot

/-- The written sign tests and the condition on the coefficient of the first residual. -/
def rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten : CalculusRule :=
  { rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion with
    id := "integration.rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten"
    conditions := [.gt (.int 0) (.var "a"), .gt (.var "c") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "c") (.var "d"))
        (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)))) (.int 0)] }

def rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten.heads : List HeadSemantics := []

local notation "written" => rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten

private theorem same_quartic_source : ∀ r ∈ [ordinary, atRoot],
    r.x = (written).x ∧ r.body = (written).body ∧ r.independent = (written).independent := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩

local macro "readQuartic" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.SourceAt, CoverageReading.AppliesAt, CoverageReading.real,
    CoverageReading.complex, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten,
    rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot,
    rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads, PowerExtension.complex,
    evalWithPowers, undefinedAtZerosOf, undefinedOnBranchCutsOf, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update])

/-- The written signs imply that the additive root used by both variants is defined and nonzero. -/
theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants written [] [ordinary, atRoot] .real := by
  let env : String → ℝ := fun s => if s = "a" then -1 else 1
  refine ⟨by simp, same_quartic_source, ⟨.none, env, 2, by simp [HeadInterpretation.Admits], ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · readQuartic [env]
    · have hn : ∀ᶠ v : ℝ in 𝓝 2, 0 < -1 + v ^ 4 :=
        (isOpen_lt continuous_const (by fun_prop : Continuous (fun v : ℝ => -1 + v ^ 4))).mem_nhds (by norm_num)
      filter_upwards [hn] with v hv
      readQuartic [env, hv, hv.le, Real.sqrt_ne_zero'.mpr hv]
  · intro E _ env t h
    have ha := h.1 _ List.mem_cons_self
    have hc := h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have ha' : env "a" < 0 := by
      simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using ha.2.2
    have hc' : 0 < env "c" := by
      simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hc.2.2
    have hp : env "a" * env "c" ≤ 0 := (mul_neg_of_neg_of_pos ha' hc').le
    refine ⟨atRoot, by simp, ?_, h.2⟩
    readQuartic [hp, hc'.ne']

/-- The written comparisons restrict both coefficients to real values, so the constant root is defined. -/
theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants written [] [ordinary, atRoot] .complex := by
  let env : String → ℂ := fun s => if s = "a" then -1 else 1
  refine ⟨by simp, same_quartic_source, ⟨.none, env, 2, by simp [HeadInterpretation.Admits], ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · readQuartic [env, ComplexFunctions.sqrt, Complex.cpow_one]
    · have hn : ∀ᶠ v : ℂ in 𝓝 2, (-1 + v ^ 4) ∈ Complex.slitPlane :=
        ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun v : ℂ => -1 + v ^ 4))).mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      filter_upwards [hn] with v hv
      have hq : ComplexFunctions.sqrt (-1 + v ^ 4) ≠ 0 := by
        intro hz
        exact Complex.slitPlane_ne_zero hv ((complex_sqrt_eq_zero _).mp hz)
      readQuartic [env, hv, hq]
  · intro E _ env t h
    have hc := h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc' : 0 < (env "c").re := by simpa [evalWithPowers] using hc.2.2.2.2
    refine ⟨atRoot, by simp, ?_, h.2⟩
    have hc0 : env "c" ≠ 0 := fun hz => by simp [hz] at hc'
    readQuartic [hc0]

/-- The written signs suffice for the unchanged real expansion. -/
theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten.heads written .real := by
  have h := rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot_holds_real
  refine ⟨h.1, fun E hE env hc => h.2 E hE env ?_⟩
  intro c hmem
  simp only [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have ha := (hc _ List.mem_cons_self).2.2
  have hc' := (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2
  have ha₀ : env "a" < 0 := by
    simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using ha
  have hc₀ : 0 < env "c" := by
    simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hc'
  have hp : env "a" * env "c" ≤ 0 := (mul_neg_of_neg_of_pos ha₀ hc₀).le
  rcases hmem with rfl | rfl <;> readQuartic [hp, hc₀.ne']

/-- The written signs suffice also when constant radicals have complex principal values. -/
theorem rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten.heads written .complex := by
  have h := rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot_holds_complex
  refine ⟨h.1, fun E hE => ⟨?_, ?_, ?_⟩⟩
  · simp [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion]
  · simp [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionAsWritten, rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansion]
  · intro env hc
    refine (h.2 E hE).2.2 env ?_
    intro c hmem
    simp only [rubi01_02_02_03Rule040QuadraticBinomialOverSqrtQuarticBinomialExpansionWithDefinedAdditiveRoot, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hc' : 0 < (env "c").re := by
      simpa [evalWithPowers] using (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2.2.2
    have hc0 : env "c" ≠ 0 := fun hz => by simp [hz] at hc'
    rcases hmem with rfl | rfl <;> readQuartic [hc0]

end OSR.Rubi
