module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules012To016
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PowerExtension.complex, Complex.mem_slitPlane_iff])

/-- Use the release selectors without the nondegeneracy tests of the regular chart. -/
def rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted : CalculusRule := { rubi01_03_04Rule013BinomialOverXPowerSumSubstitution with
  id := "integration.rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted"
  legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:13"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "B") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "A") (.int 2))) (.var "d")) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int 0),
    .ne (.var "n") (.int 2)]
  excluded := [] }

private def sample13 {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "n2" then 2 else if s = "a" ∨ s = "A" ∨ s = "n" then 1 else 0

/-- At `n = 1`, `B = 0`, `a = A = 1`, and `b = c = d = 0`, the written change of variable divides by zero. -/
theorem rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted_not_holds_real : ¬ rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_auxiliary_undefined (r := r) rfl sample13 (1 : ℝ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) _ rfl ?_
  · intro i hi
    simp only [r, rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      real_defined [sample13, FieldInterpretation.real, PowerExtension.real]
  · have hz : ∀ᶠ x : ℝ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne (by norm_num)
    filter_upwards [hz] with x hx
    real_defined [r, rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted, rubi01_03_04Rule013BinomialOverXPowerSumSubstitution, sample13, FieldInterpretation.real,
      PowerExtension.real, hx, Real.rpow_one, Real.rpow_neg_one, show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩,
      show ∃ k : ℤ, (2 : ℝ) = k from ⟨2, by norm_num⟩, show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by norm_num⟩,
      show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩]
  · real_defined [r, rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted, rubi01_03_04Rule013BinomialOverXPowerSumSubstitution, sample13, FieldInterpretation.real,
      PowerExtension.real, Real.rpow_ofNat, Real.rpow_zero]

/-- At `n = 1`, `B = 0`, `a = A = 1`, and `b = c = d = 0`, the written change of variable divides by zero. -/
theorem rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted_not_holds_complex : ¬ rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_auxiliary_undefined (r := r) rfl sample13 (1 : ℂ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) _ rfl ?_
  · intro i hi
    simp only [r, rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      principal_defined [sample13, FieldInterpretation.complex, PowerExtension.complex]
  · have hz : ∀ᶠ x : ℂ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne (by norm_num)
    filter_upwards [hz] with x hx
    principal_defined [r, rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted, rubi01_03_04Rule013BinomialOverXPowerSumSubstitution, sample13, FieldInterpretation.complex,
      PowerExtension.complex, hx, Complex.cpow_one, Complex.cpow_neg_one, show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩, show ∃ k : ℤ, (2 : ℂ) = k from ⟨2, by norm_num⟩, show ∃ k : ℤ, (0 : ℂ) = k from ⟨0, by norm_num⟩, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩]
  · principal_defined [r, rubi01_03_04Rule013BinomialOverXPowerSumSubstitutionAsPrinted, rubi01_03_04Rule013BinomialOverXPowerSumSubstitution, sample13, FieldInterpretation.complex,
      PowerExtension.complex, Complex.cpow_ofNat, Complex.cpow_zero]

/-- Use the release selectors without the nondegeneracy tests of the regular chart. -/
def rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted : CalculusRule := { rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution with
  id := "integration.rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted"
  legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:14"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "k") (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "B") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "A") (.int 2))) (.var "d")) (.pow (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "A")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.int 0)]
  excluded := [] }

private def sample14 {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "m" then -1 else if s = "a" ∨ s = "B" ∨ s = "n" then 1 else if s = "n2" then 2 else 0

/-- At `m = -1`, `A = 0`, `n = B = a = 1`, and `b = c = d = 0`, the written change of variable divides by zero. -/
theorem rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted_not_holds_real : ¬ rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_auxiliary_undefined (r := r) rfl sample14 (1 : ℝ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) _ rfl ?_
  · intro i hi
    simp only [r, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      real_defined [sample14, FieldInterpretation.real, PowerExtension.real]
  · have hz : ∀ᶠ x : ℝ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne (by norm_num)
    filter_upwards [hz] with x hx
    real_defined [r, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution, sample14, FieldInterpretation.real,
      PowerExtension.real, hx, Real.rpow_one, Real.rpow_neg_one, show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩,
      show ∃ k : ℤ, (2 : ℝ) = k from ⟨2, by norm_num⟩, show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by norm_num⟩,
      show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩]
  · real_defined [r, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution, sample14, FieldInterpretation.real,
      PowerExtension.real, Real.rpow_ofNat, Real.rpow_zero]

/-- At `m = -1`, `A = 0`, `n = B = a = 1`, and `b = c = d = 0`, the written change of variable divides by zero. -/
theorem rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted_not_holds_complex : ¬ rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_auxiliary_undefined (r := r) rfl sample14 (1 : ℂ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) _ rfl ?_
  · intro i hi
    simp only [r, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      principal_defined [sample14, FieldInterpretation.complex, PowerExtension.complex]
  · have hz : ∀ᶠ x : ℂ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne (by norm_num)
    filter_upwards [hz] with x hx
    principal_defined [r, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution, sample14, FieldInterpretation.complex,
      PowerExtension.complex, hx, Complex.cpow_one, Complex.cpow_neg_one, show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩, show ∃ k : ℤ, (2 : ℂ) = k from ⟨2, by norm_num⟩, show ∃ k : ℤ, (0 : ℂ) = k from ⟨0, by norm_num⟩, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩]
  · principal_defined [r, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitutionAsPrinted, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution, sample14, FieldInterpretation.complex,
      PowerExtension.complex, Complex.cpow_ofNat, Complex.cpow_zero]

end OSR.Rubi
