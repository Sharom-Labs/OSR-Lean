module

public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.DoubledExponents

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

local notation "ordinary" => rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion
local notation "wide" => rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients
local notation "positive" => rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate

/-- The two printed relations; neither imposes a positive scale for a root. -/
def rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten : CalculusRule :=
  { rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion with
    id := "integration.rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten"
    conditions := (ordinary).conditions.take 2 }

local notation "written" => rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten

local macro "readCubics" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
    ConditionHoldsWithPowers, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Expr.closed, Expr.variesWith,
    Expr.varList, CalculusRule.varyingVariables, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    Complex.cpow_natCast, Complex.cpow_neg, intValue?_eq_some_iff, Function.update,
    rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten,
    rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion,
    rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients] $loc)

/-- The written relations force nonzero coefficients, and the constant principal root also covers negative scales. -/
theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants written [] [wide, positive] .complex := by
  let env : String → ℂ := fun s => if s = "a" then 8 else if s = "d" then -1 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · readCubics [env] at ⊢
  · have h1 : ∀ᶠ v : ℂ in 𝓝 0, 1 + -1 * v^3 ∈ Complex.slitPlane :=
      (show Continuous (fun v : ℂ => 1 + -1 * v^3) by fun_prop).continuousAt.eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h2 : ∀ᶠ v : ℂ in 𝓝 0, 8 + v^3 ≠ 0 :=
      (show Continuous (fun v : ℂ => 8 + v^3) by fun_prop).continuousAt.eventually_ne (by norm_num)
    filter_upwards [h1,h2] with v h1 h2
    simp only [neg_one_mul] at h1
    have hs := sqrt_ne_zero (Complex.slitPlane_ne_zero h1)

    readCubics [env, h1, h2, hs] at ⊢
  · intro E _ env t h
    refine ⟨wide, by simp, ?_, h.2⟩
    have hne := h.1 _ List.mem_cons_self
    have heq := h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    readCubics [Complex.cpow_zero] at hne heq
    have hbc : env "b" * env "c" ≠ 0 := by
      intro hz
      apply hne
      linear_combination 9 * hz - heq
    have had : env "a" * env "d" ≠ 0 := by
      intro hz
      apply hbc
      have hh : 8 * (env "b" * env "c") = 0 := by linear_combination heq - hz
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    have ha := left_ne_zero_of_mul had
    have hb := left_ne_zero_of_mul hbc
    have hc := right_ne_zero_of_mul hbc
    have hd := right_ne_zero_of_mul had
    readCubics [Complex.cpow_zero, hne, heq, ha, hb, hc, hd, sqrt_ne_zero (mul_ne_zero hd (inv_ne_zero hc))] at ⊢

end OSR.Rubi
