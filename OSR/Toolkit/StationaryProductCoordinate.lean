module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Derivative

@[expose] public section

/-! A stationary coordinate may stay in the domain of a function even when
that function is not defined on any neighborhood in the target. The written
residual integral still requires an open target neighborhood. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The calculus fields of the repeated product-coordinate rule with no added test. -/
def unguardedProductCoordinate : CalculusRule where
  id := "unguardedProductCoordinate"
  priority := 0
  description := "Fields of the product substitution without its domain test"
  provenance := default
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "a") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))))]

/-- The calculus fields of the single-coordinate rule with no added test. -/
def unguardedSingleCoordinate : CalculusRule where
  id := "unguardedSingleCoordinate"
  priority := 0
  description := "Fields of the single-function substitution without its domain test"
  provenance := default
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.fn "g" (.args [(.var "x")]))])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.fn "g" (.args [(.var "x")])))]

private noncomputable def stationaryWitness (𝕜 : Type) [NontriviallyNormedField 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning)] with
    fn := fun _ _ => 0
    fnDefined := fun f xs => f ≠ "u" ∨ xs = [0] }

private theorem stationaryWitness_admits_real : (stationaryWitness ℝ).Admits HeadSemantics.real [Heads.derivative] := by
  intro h hm m hval
  obtain rfl := List.mem_singleton.mp hm
  obtain rfl : OSR.Heads.derivativeMeaning = m := Option.some.inj hval
  simp [HeadInterpretation.GivesMeaning, Heads.derivative, Heads.derivativeMeaning, stationaryWitness,
    HeadInterpretation.ofList, lookupMeaning]

private theorem stationaryWitness_admits_complex : (stationaryWitness ℂ).Admits HeadSemantics.complex [Heads.derivative] := by
  intro h hm m hval
  obtain rfl := List.mem_singleton.mp hm
  obtain rfl : OSR.Heads.derivativeMeaning = m := Option.some.inj hval
  simp [HeadInterpretation.GivesMeaning, Heads.derivative, Heads.derivativeMeaning, stationaryWitness,
    HeadInterpretation.ofList, lookupMeaning]

private theorem not_eventually_eq_zero (𝕜 : Type) [NontriviallyNormedField 𝕜] :
    ¬ ∀ᶠ w in 𝓝 (0 : 𝕜), w = 0 := by
  intro h
  obtain ⟨w, hw, h0⟩ := (dense_compl_singleton (0 : 𝕜)).inter_nhds_nonempty h
  exact hw h0

/-- With `a = 1`, `f = g = 0`, and `u` defined only at zero, the real source
has a value everywhere; the written residual has no target neighborhood. -/
theorem unguardedProductCoordinate_not_holds_real :
    ¬ unguardedProductCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .real := by
  intro H
  have h := H.2 _ stationaryWitness_admits_real
  have bad := (h (fun _ => 1) (by simp [unguardedProductCoordinate]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedProductCoordinate])
  · apply not_eventually_eq_zero ℝ
    simpa [unguardedProductCoordinate, substitutedValueAtWithPowers, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, Expr.args,
      stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedProductCoordinate, stationaryWitness, FieldInterpretation.withHeadInterpretation,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

/-- The same stationary witness works over ℂ without invoking a branch cut. -/
theorem unguardedProductCoordinate_not_holds_complex :
    ¬ unguardedProductCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .complex := by
  intro H
  have h := (H.2 _ stationaryWitness_admits_complex).2.2
  have bad := (h (fun _ => 1) (by simp [unguardedProductCoordinate]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedProductCoordinate])
  · apply not_eventually_eq_zero ℂ
    simpa [unguardedProductCoordinate, substitutedValueAtWithPowers, HasValueOffCuts,
      ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, evalWithPowers, Expr.args,
      stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedProductCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

/-- With `g = 0` and `u` defined only at zero, the real source
has a value everywhere; the written residual has no target neighborhood. -/
theorem unguardedSingleCoordinate_not_holds_real :
    ¬ unguardedSingleCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .real := by
  intro H
  have h := H.2 _ stationaryWitness_admits_real
  have bad := (h (fun _ => 1) (by simp [unguardedSingleCoordinate]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedSingleCoordinate])
  · apply not_eventually_eq_zero ℝ
    simpa [unguardedSingleCoordinate, substitutedValueAtWithPowers, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, Expr.args,
      stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedSingleCoordinate, stationaryWitness, FieldInterpretation.withHeadInterpretation,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

/-- The same stationary witness works over ℂ without invoking a branch cut. -/
theorem unguardedSingleCoordinate_not_holds_complex :
    ¬ unguardedSingleCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .complex := by
  intro H
  have h := (H.2 _ stationaryWitness_admits_complex).2.2
  have bad := (h (fun _ => 1) (by simp [unguardedSingleCoordinate]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedSingleCoordinate])
  · apply not_eventually_eq_zero ℂ
    simpa [unguardedSingleCoordinate, substitutedValueAtWithPowers, HasValueOffCuts,
      ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, evalWithPowers, Expr.args,
      stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedSingleCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

end OSR.Toolkit
