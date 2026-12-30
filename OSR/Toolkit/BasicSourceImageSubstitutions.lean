module

public import OSR.Toolkit.SourceImageDomain
public import OSR.Toolkit.StationaryProductCoordinate

@[expose] public section

/-! The target neighborhood is required only at images of regular source points. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

section
variable (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) (hi : DefinedNearHeadHasItsMeaning I)
include L rd hi

/-- The written substitution needs only the target neighborhoods reached by the source. -/
theorem InterpretationLaws.substitution_holds_for_unknown_function_on_source_image :
    SubstitutionHoldsForAllExponents I P "x"
      [sourceImageDomain "x" "u" unguardedSingleCoordinate.body (.fn "g" (.args [(.var "x")]))]
      unguardedSingleCoordinate.body unguardedSingleCoordinate.result
      unguardedSingleCoordinate.integrals unguardedSingleCoordinate.substs := by
  unfold unguardedSingleCoordinate
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  have hU := source_image_neighborhood L hi hc.1 hF
  read_rule at hF hU ⊢
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  specialize hU (hF.mono fun _ h => by tauto) (hF.mono fun _ h => by tauto)
  refine ⟨fun v => I.ext.fn "g" [v], _, 1, k2.self_of_nhds, hF.mono fun v hv => by tauto,
    fun v => by read_rule, hU.mono fun w hw => by tauto, by read_rule; ring, hF.mono fun v hv Φ => ?_⟩
  read_rule
  simp

/-- The written substitution needs only the target neighborhoods reached by the source. -/
theorem InterpretationLaws.substitution_holds_for_function_mul_function_on_source_image :
    SubstitutionHoldsForAllExponents I P "x"
      [sourceImageDomain "x" "u" unguardedProductCoordinate.body (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))]
      unguardedProductCoordinate.body unguardedProductCoordinate.result
      unguardedProductCoordinate.integrals unguardedProductCoordinate.substs := by
  unfold unguardedProductCoordinate
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  have hU := source_image_neighborhood L hi hc.1 hF
  read_rule at hF hU ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  specialize hU (hF.mono fun _ h => by tauto) (hF.mono fun _ h => by tauto)
  refine ⟨fun v => I.ext.fn "f" [v] * I.ext.fn "g" [v], _, env "a", k1.self_of_nhds.fun_mul k2.self_of_nhds, hF.mono fun v hv => by tauto,
    fun v => by read_rule, hU.mono fun w hw => by tauto, by read_rule; ring, hF.mono fun v hv Φ => ?_⟩
  read_rule

end

end OSR.Toolkit
