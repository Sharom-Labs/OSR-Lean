module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Derivative

@[expose] public section

/-! A stationary coordinate may stay in the domain of a function even when
that function is not defined on any neighborhood in the target. The written
residual integral still requires an open target neighborhood. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The written left-power substitution with only its coefficient balance. -/
def unguardedLeftPoweredCoordinate : CalculusRule where
  id := "unguardedLeftPoweredCoordinate"
  priority := 0
  description := "Written power substitution with its coefficient balance"
  provenance := default
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "b") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))))]
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))]

/-- The written right-power substitution with only its coefficient balance. -/
def unguardedRightPoweredCoordinate : CalculusRule where
  id := "unguardedRightPoweredCoordinate"
  priority := 0
  description := "Written power substitution with its coefficient balance"
  provenance := default
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))]
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.var "b")]

/-- The written both-power substitution with only its coefficient balance. -/
def unguardedBothPoweredCoordinate : CalculusRule where
  id := "unguardedBothPoweredCoordinate"
  priority := 0
  description := "Written power substitution with its coefficient balance"
  provenance := default
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))]
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))]

private noncomputable def stationaryWitness (𝕜 : Type) [NontriviallyNormedField 𝕜] (total : Bool := false) : HeadInterpretation 𝕜 :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning)] with
    fn := fun f _ => if f = "u" then 0 else 1
    fnDefined := fun f xs => f ≠ "u" ∨ total = true ∨ xs = [1] }

private theorem stationaryWitness_admits_real {total : Bool} : (stationaryWitness ℝ total).Admits HeadSemantics.real [Heads.derivative] := by
  intro h hm m hval
  obtain rfl := List.mem_singleton.mp hm
  obtain rfl : OSR.Heads.derivativeMeaning = m := Option.some.inj hval
  simp [HeadInterpretation.GivesMeaning, Heads.derivative, Heads.derivativeMeaning, stationaryWitness,
    HeadInterpretation.ofList, lookupMeaning]

private theorem stationaryWitness_admits_complex {total : Bool} : (stationaryWitness ℂ total).Admits HeadSemantics.complex [Heads.derivative] := by
  intro h hm m hval
  obtain rfl := List.mem_singleton.mp hm
  obtain rfl : OSR.Heads.derivativeMeaning = m := Option.some.inj hval
  simp [HeadInterpretation.GivesMeaning, Heads.derivative, Heads.derivativeMeaning, stationaryWitness,
    HeadInterpretation.ofList, lookupMeaning]

private theorem not_eventually_eq_one (𝕜 : Type) [NontriviallyNormedField 𝕜] :
    ¬ ∀ᶠ w in 𝓝 (1 : 𝕜), w = 1 := by
  intro h
  obtain ⟨w, hw, h0⟩ := (dense_compl_singleton (1 : 𝕜)).inter_nhds_nonempty h
  exact hw h0

private def witnessEnv {𝕜 : Type} [Zero 𝕜] [One 𝕜] (k : String) : 𝕜 :=
  if k = "a" || k = "b" then 1 else 0

/-- At `x = 0`, take `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`. The written residual has no target neighborhood. -/
theorem unguardedLeftPoweredCoordinate_not_holds_real :
    ¬ unguardedLeftPoweredCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .real := by
  intro H
  have h := H.2 _ (stationaryWitness_admits_real (total := false))
  have bad := (h witnessEnv (by simp [unguardedLeftPoweredCoordinate, ConditionHoldsWithPowers, witnessEnv,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedLeftPoweredCoordinate])
  · apply not_eventually_eq_one ℝ
    simpa [unguardedLeftPoweredCoordinate, substitutedValueAtWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, evalWithPowers, Expr.args, witnessEnv,
      PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow, stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedLeftPoweredCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation, DefinedWithPowers, DefinedArgumentsWithPowers,
      witnessEnv, PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

/-- At `x = 0`, take `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`. The written residual has no target neighborhood. -/
theorem unguardedLeftPoweredCoordinate_not_holds_complex :
    ¬ unguardedLeftPoweredCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .complex := by
  intro H
  have h := (H.2 _ (stationaryWitness_admits_complex (total := false))).2.2
  have bad := (h witnessEnv (by simp [unguardedLeftPoweredCoordinate, ConditionHoldsWithPrincipalValues, witnessEnv,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedLeftPoweredCoordinate])
  · apply not_eventually_eq_one ℂ
    simpa [unguardedLeftPoweredCoordinate, substitutedValueAtWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      evalArgumentsWithPowers, evalWithPowers, Expr.args, witnessEnv,
      PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane, stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedLeftPoweredCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      witnessEnv, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

/-- At `x = 0`, take `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`. The written residual has no target neighborhood. -/
theorem unguardedRightPoweredCoordinate_not_holds_real :
    ¬ unguardedRightPoweredCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .real := by
  intro H
  have h := H.2 _ (stationaryWitness_admits_real (total := false))
  have bad := (h witnessEnv (by simp [unguardedRightPoweredCoordinate, ConditionHoldsWithPowers, witnessEnv,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedRightPoweredCoordinate])
  · apply not_eventually_eq_one ℝ
    simpa [unguardedRightPoweredCoordinate, substitutedValueAtWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, evalWithPowers, Expr.args, witnessEnv,
      PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow, stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedRightPoweredCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation, DefinedWithPowers, DefinedArgumentsWithPowers,
      witnessEnv, PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

/-- At `x = 0`, take `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`. The written residual has no target neighborhood. -/
theorem unguardedRightPoweredCoordinate_not_holds_complex :
    ¬ unguardedRightPoweredCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .complex := by
  intro H
  have h := (H.2 _ (stationaryWitness_admits_complex (total := false))).2.2
  have bad := (h witnessEnv (by simp [unguardedRightPoweredCoordinate, ConditionHoldsWithPrincipalValues, witnessEnv,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedRightPoweredCoordinate])
  · apply not_eventually_eq_one ℂ
    simpa [unguardedRightPoweredCoordinate, substitutedValueAtWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      evalArgumentsWithPowers, evalWithPowers, Expr.args, witnessEnv,
      PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane, stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedRightPoweredCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      witnessEnv, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

/-- At `x = 0`, take `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`. The written residual has no target neighborhood. -/
theorem unguardedBothPoweredCoordinate_not_holds_real :
    ¬ unguardedBothPoweredCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .real := by
  intro H
  have h := H.2 _ (stationaryWitness_admits_real (total := false))
  have bad := (h witnessEnv (by simp [unguardedBothPoweredCoordinate, ConditionHoldsWithPowers, witnessEnv,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedBothPoweredCoordinate])
  · apply not_eventually_eq_one ℝ
    simpa [unguardedBothPoweredCoordinate, substitutedValueAtWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, evalWithPowers, Expr.args, witnessEnv,
      PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow, stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedBothPoweredCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation, DefinedWithPowers, DefinedArgumentsWithPowers,
      witnessEnv, PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

/-- At `x = 0`, take `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`. The written residual has no target neighborhood. -/
theorem unguardedBothPoweredCoordinate_not_holds_complex :
    ¬ unguardedBothPoweredCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .complex := by
  intro H
  have h := (H.2 _ (stationaryWitness_admits_complex (total := false))).2.2
  have bad := (h witnessEnv (by simp [unguardedBothPoweredCoordinate, ConditionHoldsWithPrincipalValues, witnessEnv,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane]) 0 ?_).1
      ("I1", .fn "u" (.args [.var "x"])) (by simp [unguardedBothPoweredCoordinate])
  · apply not_eventually_eq_one ℂ
    simpa [unguardedBothPoweredCoordinate, substitutedValueAtWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      evalArgumentsWithPowers, evalWithPowers, Expr.args, witnessEnv,
      PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane, stationaryWitness, FieldInterpretation.withHeadInterpretation] using bad.2
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedBothPoweredCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      witnessEnv, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]

private def divisorEnv {𝕜 : Type} [One 𝕜] [Neg 𝕜] (k : String) : 𝕜 :=
  if k = "p" || k = "q" then -1 else 1

/-- At `x = 0` with `a=b=1`, `p=q=-1`, `f=g=1`, and `u=0` everywhere,
the coefficient balance holds and the entire residual is defined, but the
written prefactor divides by `p+1=0`. -/
theorem unguardedBothPoweredCoordinate_zero_divisor_not_holds_real :
    ¬ unguardedBothPoweredCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .real := by
  intro H
  have h := H.2 _ (stationaryWitness_admits_real (total := true))
  have hΦ := (h divisorEnv (by simp [unguardedBothPoweredCoordinate, ConditionHoldsWithPowers, divisorEnv,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow]) 0 ?_).2 (fun _ _ => 0) ?_
  · simpa [unguardedBothPoweredCoordinate, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      assignmentWithSubstitutedIntegralValuesWithPowers, divisorEnv, Expr.closed, PowerExtension.realWithHeads, PowerExtension.real] using hΦ.1.self_of_nhds
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedBothPoweredCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation, DefinedWithPowers, DefinedArgumentsWithPowers,
      divisorEnv, PowerExtension.realWithHeads, PowerExtension.real, Real.one_rpow, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]
  · intro i hi
    simp only [unguardedBothPoweredCoordinate, List.mem_singleton] at hi
    subst i
    simpa [unguardedBothPoweredCoordinate, stationaryWitness, FieldInterpretation.withHeadInterpretation,
      evalWithPowers, evalArgumentsWithPowers, Expr.args] using
      (hasDerivAt_const (substitutedValueAtWithPowers _ _ divisorEnv unguardedBothPoweredCoordinate.substs
        "x" "I1" (0 : ℝ)) (0 : ℝ))

/-- At `x = 0` with `a=b=1`, `p=q=-1`, `f=g=1`, and `u=0` everywhere,
the coefficient balance holds and the entire residual is defined, but the
written prefactor divides by `p+1=0`. -/
theorem unguardedBothPoweredCoordinate_zero_divisor_not_holds_complex :
    ¬ unguardedBothPoweredCoordinate.HoldsForAllExponentsWithHeads [Heads.derivative] .complex := by
  intro H
  have h := (H.2 _ (stationaryWitness_admits_complex (total := true))).2.2
  have hΦ := (h divisorEnv (by simp [unguardedBothPoweredCoordinate, ConditionHoldsWithPrincipalValues, divisorEnv,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane]) 0 ?_).2 (fun _ _ => 0) ?_
  · simpa [unguardedBothPoweredCoordinate, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.slitPlane, evalWithPowers,
      assignmentWithSubstitutedIntegralValuesWithPowers, divisorEnv, Expr.closed, PowerExtension.realWithHeads, PowerExtension.real] using hΦ.1.self_of_nhds
  · apply Filter.Eventually.of_forall
    intro v
    simp [unguardedBothPoweredCoordinate, undefinedAtZerosOf, undefinedOnBranchCutsOf,
      stationaryWitness, FieldInterpretation.withHeadInterpretation, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      divisorEnv, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_cpow, Complex.one_mem_slitPlane, evalWithPowers, evalArgumentsWithPowers,
      DefinedSomewhere, evalBodiesAsFunctions, Expr.args, eval, evalArguments, Defined, DefinedArguments,
      HeadInterpretation.ofList, lookupMeaning, Heads.derivativeMeaning]
  · intro i hi
    simp only [unguardedBothPoweredCoordinate, List.mem_singleton] at hi
    subst i
    simpa [unguardedBothPoweredCoordinate, stationaryWitness, FieldInterpretation.withHeadInterpretation,
      evalWithPowers, evalArgumentsWithPowers, Expr.args] using
      (hasDerivAt_const (substitutedValueAtWithPowers _ _ divisorEnv unguardedBothPoweredCoordinate.substs
        "x" "I1" (0 : ℂ)) (0 : ℂ))

end OSR.Toolkit
