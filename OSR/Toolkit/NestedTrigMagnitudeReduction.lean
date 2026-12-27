module

public import OSR.Toolkit.SeparatePowerMagnitude
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Extract the magnitude of a scale outside a nested trigonometric power -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.MagnitudePowerTransfer
open OSR.Toolkit.SeparatePowerMagnitude (normalized)

/-- The inner trigonometric power is evaluated before separating the outer magnitude. -/
def nestedTrigMagnitudeBase (op : UnaryOperation) : Expr :=
  .pow (mul (v "c") (.app1 op (add (v "e") (mul (v "f") (v "x"))))) (v "n")

/-- Interpreting function metavariables does not change the magnitude and power laws over ℝ. -/
theorem MagnitudePowerTransfer.real_with_heads (E : HeadInterpretation ℝ) :
    Laws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  absDefined := MagnitudePowerTransfer.real.absDefined
  pos := MagnitudePowerTransfer.real.pos
  powPos := MagnitudePowerTransfer.real.powPos
  absMul := MagnitudePowerTransfer.real.absMul
  split := MagnitudePowerTransfer.real.split
  mulPow := MagnitudePowerTransfer.real.mulPow
  addPow := MagnitudePowerTransfer.real.addPow

/-- Interpreting function metavariables does not change the magnitude and power laws over ℂ. -/
theorem MagnitudePowerTransfer.complex_with_heads (E : HeadInterpretation ℂ) :
    Laws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  absDefined := MagnitudePowerTransfer.complex.absDefined
  pos := MagnitudePowerTransfer.complex.pos
  powPos := MagnitudePowerTransfer.complex.powPos
  absMul := MagnitudePowerTransfer.complex.absMul
  split := MagnitudePowerTransfer.complex.split
  mulPow := MagnitudePowerTransfer.complex.mulPow
  addPow := MagnitudePowerTransfer.complex.addPow

/-- The function multiplying the nested power keeps its own domain and value. -/
theorem weighted_nested_trig_magnitude_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) (U W : Expr) :
    ReductionHoldsForAllExponents I P "x" [] (mul U (.pow (mul (v "b") W) (v "p")))
      (mul (.pow (magnitude (v "b")) (v "p")) (v "I1"))
      [("I1", mul U (normalized (v "b") W (v "p")))] := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hu, hw, hm⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hm
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "b")) (env "p"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨hu, ⟨⟨hw, ⟨⟨hw, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hw, S.absDefined _⟩, hb⟩⟩,
    ⟨S.absDefined _, ha⟩, ?_⟩
  rw [zero_add, mul_left_comm, he]

/-- The unweighted reduction makes the same factorization, without adding a weight. -/
theorem nested_trig_magnitude_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) (W : Expr) :
    ReductionHoldsForAllExponents I P "x" [] (.pow (mul (v "b") W) (v "p"))
      (mul (.pow (magnitude (v "b")) (v "p")) (v "I1"))
      [("I1", normalized (v "b") W (v "p"))] := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [normalized, phase, magnitude, mul, inv, v] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hw, hm⟩ := ht
  obtain ⟨h0, hp, ha, hb, he⟩ := SeparatePowerMagnitude.values L S hm
  exact ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "b")) (env "p"), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨hw, ⟨⟨hw, S.absDefined _⟩, h0⟩⟩, hp⟩, ⟨⟨hw, S.absDefined _⟩, hb⟩⟩,
    ⟨S.absDefined _, ha⟩, by rw [zero_add, he]⟩

end OSR.Toolkit
