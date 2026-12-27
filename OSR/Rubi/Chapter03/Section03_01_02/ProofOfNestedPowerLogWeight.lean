module

public import OSR.Rubi.Chapter03.Section03_01_02.ProofsRules007To011OfXPower
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Principal values in the nested-power log weight

The condition tests `d (-1)^q` only in its last alternative. If `q` is not an
integer, the preceding alternative already holds; otherwise the integer power
is defined in both interpretations. No global requirement on `(-1)^q` is needed.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

local notation "R" => rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate

private theorem nested_power_conditions (env : String → ℂ) {c : Condition} (hm : c ∈ (R).conditions)
    (h : ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c) :
    ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
  simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate, List.mem_singleton] at hm
  subst c
  simp [ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, DefinedWithPowers, HasValueOffCuts,
    evalWithPowers, PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList,
    PrincipalDomain.complex] at h ⊢
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · by_cases hq : ∃ k : ℤ, env "q" = k
    · obtain ⟨k, hk⟩ := hq
      refine Or.inr (Or.inr (Or.inr ⟨?_, h⟩))
      exact Or.inr ⟨k, hk⟩
    · exact Or.inr (Or.inr (Or.inl fun k hk => hq ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).1 hk⟩))

/-- The last alternative in the condition need not be defined on the older branch. -/
theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_holds_complex :
    (R).HoldsForAllExponents .complex := by
  exact holdsOnDomain_mono
    (fun _ => definedWithPowers_of_hasValueOffCuts PrincipalValueLaws.complex (varying := (R).varyingVariables) (by decide))
    (fun _ hm env => nested_power_conditions env hm)
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers PrincipalValueLaws.complex _)
    (holdsOffAllCuts_complex_iff.1 rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_holds_off_all_cuts)

/-- A fractional-order assignment, with `m q = 0`. -/
noncomputable def nestedPowerHalfOrder (s : String) : ℂ :=
  if s = "q" then 1 / 2 else if s = "m" ∨ s = "b" ∨ s = "n" then 0 else 1

/-- The condition and original source are defined for a nonintegral `q`. -/
theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate_half_order_instance :
    (∀ c ∈ (R).conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex nestedPowerHalfOrder c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      (R).varyingVariables (Function.update nestedPowerHalfOrder "x" v) (R).body := by
  constructor
  · intro c hc
    simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate, List.mem_singleton] at hc
    subst c
    left
    norm_num [nestedPowerHalfOrder, ConditionHoldsWithPrincipalValues, evalWithPowers, HasValueOffCuts,
      FieldInterpretation.complex, intValue?_eq_some_iff]
  · have hS : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hS] with v hv
    have hz := Complex.slitPlane_ne_zero hv
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate,
      rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting, nestedPowerHalfOrder,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith,
      Expr.varList, Expr.closed, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      PrincipalDomain.complex, hv, hz, Complex.cpow_ne_zero_iff]
    exact Or.inr ⟨0, Int.cast_zero.symm⟩

end OSR.Rubi
