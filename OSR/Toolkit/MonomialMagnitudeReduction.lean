module

public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Extract a constant monomial magnitude without changing the power's phase -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- Take `|e|^m` out of `(e x)^m W(x)`, keeping the phase of `e x` and the weight `W`. -/
theorem monomial_magnitude_reduction_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) (W : Expr) :
    ReductionHoldsForAllExponents I P "x" [] (mul (.pow (mul (v "e") (v "x")) (v "m")) W)
      (mul (.pow (magnitude (v "e")) (v "m")) (v "I1"))
      [("I1", mul (normalized (v "e") (v "x") (v "m")) W)] := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hm, hw⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hm
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "e")) (env "m"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨⟨S.absDefined _, h0⟩, hp⟩, ⟨S.absDefined _, hb⟩⟩, hw⟩, ⟨S.absDefined _, ha⟩, ?_⟩
  rw [zero_add, ← mul_assoc, he]

end OSR.Toolkit
