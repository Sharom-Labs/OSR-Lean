module

public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Extract a constant scale from a weighted power -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- Extract the magnitude of a constant scale from the power on the right, preserving the weight on the left. -/
theorem weighted_scale_magnitude_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) (U W : Expr)
    (scale q : String) (hsx : scale ≠ "x") (hqx : q ≠ "x")
    (hsi : scale ≠ "I1") (hqi : q ≠ "I1") :
    ReductionHoldsForAllExponents I P "x" [] (mul U (.pow (mul (v scale) W) (v q)))
      (mul (.pow (magnitude (v scale)) (v q)) (v "I1"))
      [("I1", mul U (normalized (v scale) W (v q)))] := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Function.update_of_ne hsx, Function.update_of_ne hqx, hsi, hqi, ite_false] at ht ⊢
  obtain ⟨hu, hw, hm⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hm
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env scale)) (env q), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨hu, ⟨⟨hw, ⟨⟨hw, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hw, S.absDefined _⟩, hb⟩⟩,
    (fun _ => ⟨S.absDefined _, ha⟩), ?_⟩
  rw [zero_add, mul_left_comm, he]

end OSR.Toolkit
