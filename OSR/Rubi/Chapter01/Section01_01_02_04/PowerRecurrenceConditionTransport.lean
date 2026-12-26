module

public import OSR.Toolkit.ConditionWeakening
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi 1.1.2.4: the denominator left by a strict bound on a power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A power less than `-1` avoids the pole at `-1`. Only that pole is needed
by the recurrences that divide by the exponent plus one. -/
theorem quadratic_power_add_one_conditions {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (name : String)
    {strong weak : List Condition} (ho : .gt (.int (-1)) (.var name) ∈ strong)
    (h : weak ⊆ .ne (.app2 .add (.var name) (.int 1)) (.int 0) :: strong) :
    ConditionsImply I P strong weak := by
  intro env hs c hc
  rcases List.mem_cons.1 (h hc) with rfl | hmem
  · have hp : I.lt (env name) (-1) := by simpa [evalWithPowers] using (hs _ ho).2.2
    have hn : env name + 1 ≠ 0 := fun he =>
      O.combination _ _ _ _ 1 0 0 (by decide) hp hp (by push_cast; linear_combination -he)
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn
  · exact hs _ hmem

end OSR.Rubi
