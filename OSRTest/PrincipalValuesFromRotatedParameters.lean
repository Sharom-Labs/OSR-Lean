import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowersBesideQuadraticRootsByExpansion

/-!
Rotated parameters: what the check accepts and refuses, what it reads from the conditions, and a rule that is true in the old
statement but not with principal values.
-/

namespace OSRTest.PrincipalValuesFromRotatedParameters

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi Filter Topology

private def a : Expr := .var "a"
private def b : Expr := .var "b"
private def x : Expr := .var "x"

/-- `∫ √a dx = √a x`, with the conditions `cs`. -/
private def rule (cs : List Condition) (body result : Expr) : CalculusRule where
  id := "test.rotatedParameters"
  priority := 0
  description := ""
  provenance := provenanceFromCalculusRulesAndRubi "principal-values-test"
  shape := .antideriv
  x := "x"
  independent := ["a", "b", "p"]
  conditions := cs
  body := body
  result := result

private def root (e : Expr) : Expr := .app2 .root e (.int 2)

/-! ## The check -/

example : (rule [] (root a) (.app2 .mul (root a) x)).canUseRotatedParameters [] [("a", [([], 2)])] = true := by decide

/-- A base that doesn't move can be on its cut. -/
example : (rule [] (root a) (.app2 .mul (root a) x)).canUseRotatedParameters [] [] = false := by decide

/-- A base must not move over the cut from above. -/
example : (rule [] (root a) (.app2 .mul (root a) x)).canUseRotatedParameters [] [("a", [([], -2)])] = false := by decide

/-- The terms of a sum must move together. -/
example : (rule [] (root (.app2 .add a b)) (.app2 .mul (root (.app2 .add a b)) x)).canUseRotatedParameters [] [("a", [([], 2)])] = false := by
  decide

/-- `√(a x)` in the result needs the integrand to keep `a x` off the cut. -/
example : (rule [] a (.app2 .mul a (.app2 .mul (root x) (root x)))).canUseRotatedParameters [] [("a", [([], 2)]), ("x", [([], 2)])] = false := by
  decide

/-! ## What the conditions say -/

private def ratio (e f : Expr) : Expr := .app2 .div e f

/-- `0 > -a/b` makes `b/a` positive. -/
example : (ratio b a).isPositiveIn [.gt (.int 0) (.app1 .neg (ratio a b))] = true := by decide

example : (ratio b a).isPositiveIn [.gt (.int 0) (ratio a b)] = false := by decide

/-- `a b² > 0` says nothing about `a`, because `b` can be `i`. -/
example : a.isPositiveIn [.gt (.app2 .mul a (.pow b (.int 2))) (.int 0)] = false := by decide

/-- `a b/b` is 0 for `b = 0`. -/
example : (ratio (.app2 .mul a b) b).isPositiveIn [.gt a (.int 0)] = false := by decide

/-! ## A rule that needs another condition

Rule 122 of section 1.1.2.8 has the condition `n ∉ ℤ` or `d = 0`, and that `c ^ (n + 1/2)` is defined.  In the old statement the second
one keeps `c` off the cut.  With principal values it says nothing for `c = -1`, `d = 0`, and the integrand of the residual integral has
`√(c + d x)`, which has no value there. -/

theorem rule122_not_holds_with_principal_values :
    ¬ rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.HoldsWithPrincipalValuesWithHeads
      rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "c" then -1 else 0
  have h1 := (h.2 FieldInterpretation.complex.ext (by
    simp [HeadInterpretation.Admits, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads])).2.2
  have two : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 := h1 env (by
    intro c hc
    simp only [rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inr ⟨trivial, trivial, by simp [evalWithPowers, env]⟩
    · simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, env, Expr.variesWith, Expr.varList, Expr.closed,
        PrincipalDomain.complex]) 1 (by
    filter_upwards [eventually_ne_nhds one_ne_zero] with v hv
    simp [rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers,
      rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      HasValueOffCuts, evalWithPowers, env, hv, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables]
    refine ⟨.inr ⟨by norm_num, 0, by simp⟩, ⟨two, .inl Complex.one_mem_slitPlane⟩, .inl ?_⟩
    change ¬ (1 : ℂ) ^ (2⁻¹ : ℂ) = 0
    simp)
  have h3 := (h2.1 _ (List.mem_cons_self ..)).self_of_nhds
  -- the value of `√(c + d x)` at 1
  have h4 : FieldInterpretation.complex.rootDefined (-1 + 0 * 1) 2 := h3.2.1.1.2.2.2
  rcases h4.2 with h | h
  · norm_num [Complex.mem_slitPlane_iff] at h
  · norm_num at h

end OSRTest.PrincipalValuesFromRotatedParameters
