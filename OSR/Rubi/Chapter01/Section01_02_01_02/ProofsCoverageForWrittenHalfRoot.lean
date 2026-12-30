module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsHalfRoot
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.BranchCuts

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "ordinary" => rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution
local notation "positive" => rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionPositiveArgument
local notation "offCut" => rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAwayFromBranchCuts

/-- The written rule specifies the two half-integer exponents, not every noninteger exponent. -/
def rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution with
    id := "integration.rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAsWritten"
    conditions := [.eq (.pow (.var "m") (.int 2)) (.app2 .div (.int 1) (.int 4))] }

local notation "written" => rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAsWritten

private theorem squareQuarter_ne_integer {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {m : 𝕜} (hm : m ^ 2 = (4 : 𝕜)⁻¹) (k : ℤ) : m ≠ k := by
  have hh : (1 / 2 : 𝕜) ^ 2 = (4 : 𝕜)⁻¹ := by norm_num [← div_pow]
  have hf : (m - 1 / 2) * (m + 1 / 2) = 0 := by linear_combination hm - hh
  rcases mul_eq_zero.mp hf with hf | hf
  · rw [sub_eq_zero.mp hf]; exact one_half_ne_int (𝕜 := 𝕜) k
  · intro hk
    apply one_half_ne_int (𝕜 := 𝕜) (-k)
    push_cast
    rw [← hk]
    linear_combination hf

local macro "readHalfRoot" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, CoverageReading.real, ConditionHoldsWithPrincipalValues,
    ConditionHoldsWithPowers, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Expr.closed, Expr.variesWith,
    Expr.varList, CalculusRule.varyingVariables, PowerExtension.complexWithHeads, PowerExtension.complex,
    PowerExtension.realWithHeads, PowerExtension.real, PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, FieldInterpretation.real, Complex.cpow_natCast, intValue?_eq_some_iff, Function.update,
    rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAsWritten,
    rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitution])

/-- The ordinary substitution covers the written order test in the real source domain. -/
theorem rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants written [] [ordinary, positive] .real := by
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "a" then 1 else 0
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · readHalfRoot [env]
  · have hp : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (isOpen_lt continuous_const continuous_id).mem_nhds zero_lt_one
    filter_upwards [hp] with v hv
    readHalfRoot [env, hv]
  · intro E _ env t h
    refine ⟨ordinary, by simp, ?_, h.2⟩
    have hm := (h.1 _ List.mem_cons_self).2.2
    have hm' : env "m" ^ 2 = (4 : ℝ)⁻¹ := by
      simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast, one_div] using hm
    have hn : ∀ k : ℤ, env "m" ≠ k := squareQuarter_ne_integer hm'
    readHalfRoot [hn]

/-- The same written exponent test suffices on the complex source chart. -/
theorem rubi01_02_01_02Rule078XPowerOverSqrtQuadraticSubstitutionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants written [] [ordinary, offCut] .complex := by
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "a" then 1 else 0
  refine ⟨by simp, ?_, ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · readHalfRoot [env]
  · have hp : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])
    filter_upwards [hp] with v hv
    readHalfRoot [env, hv, Complex.mem_slitPlane_iff, ComplexFunctions.sqrt]
    exact Or.inl (by simpa only [Complex.mem_slitPlane_iff] using hv)

  · intro E _ env t h
    refine ⟨ordinary, by simp, ?_, h.2⟩
    have hm := (h.1 _ List.mem_cons_self).2.2
    have hm' : env "m" ^ 2 = (4 : ℂ)⁻¹ := by
      simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, one_div] using hm
    have hn : ∀ k : ℤ, env "m" ≠ k := squareQuarter_ne_integer hm'
    readHalfRoot [hn]

end OSR.Rubi
