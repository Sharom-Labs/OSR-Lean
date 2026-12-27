module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `F^v(x)` for an unknown function `v`, and a sum with an unknown factor -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_of_laws (L : InterpretationLaws I P) (B : ExponentialBaseLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.conditions rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.body rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm] at hc hF ⊢
  read_powers at hc hF ⊢
  have k := (rd.near (f := "v") (hF.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)).self_of_nhds
  have l0 := B.ln_ne _ (by tauto) (by tauto : env "F" ≠ 1)
  refine ⟨_, _, (((B.hasDerivAt_pow_comp L.fn k (hF.mono fun v hv => hv.2.2)).const_mul (env "q")).mul_const (I.ln (env "F"))⁻¹), ?_,
    hF.mono fun v hv => ⟨by tauto, rfl⟩⟩
  · field_simp

/-- Where the square root of `F ≠ 0` has a value, every power of `F` has one. -/
def Section09_03.PowersDefinedWhereSqrtDefined (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ F : 𝕜, I.rootDefined F 2 → F ≠ 0 → ∀ p, P.powDefined F p

theorem Section09_03.powersDefinedWhereSqrtDefined_real (E : HeadInterpretation ℝ) : PowersDefinedWhereSqrtDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) := by
  intro F h h0 p
  refine .inl (lt_of_le_of_ne ?_ (Ne.symm h0))
  exact h.2

theorem Section09_03.powersDefinedWhereSqrtDefined_complex (E : HeadInterpretation ℂ) : PowersDefinedWhereSqrtDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) := by
  intro F h h0 p
  refine .inl ?_
  exact h.2.resolve_right h0

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (B : Section09_03.PowersDefinedWhereSqrtDefined I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.conditions rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.body rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.result rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.integrals rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.substs := by
  refine L.substitution_holds_near_point fun env hc t h => ?_
  rw [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution] at hc h ⊢
  read_powers at hc h ⊢
  have k := (rd.near (f := "v") (h.mono fun v hv => ⟨hv.2.1, hv.1.1.2⟩)).self_of_nhds
  have h0 := h.self_of_nhds
  have hB := B _ hc.2 (L.pow.ne_zero _ _ h0.2.2)
  refine ⟨fun v => I.ext.fn "v" [v], _, env "q", k, h.mono fun v hv => hv.2.1, fun _ => rfl,
    (L.eventually_powDefined continuousAt_id h0.1.2.2).mono fun w hw => ⟨hw, hB _⟩, by ring, .of_forall fun v Φ => ?_⟩
  read_powers

theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_of_laws (.realWithHeads E) (.real E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads]) hE)⟩

theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_of_laws (.complexWithHeads E) (.complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads]) hE)⟩


theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_complex :
    rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.HoldsForAllExponentsWithHeads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide)
    (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads, AllHeadsHaveMeaning, Heads.derivative]) (fun h => absurd rfl h) (.inl rfl)
    fun E hE δ h0 h1 => by
      exact rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1) (ExponentialBaseLaws.turned E δ) (by
        have h := derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads]) hE
        exact ⟨h.val, h.dom⟩)
theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_of_laws (.realWithHeads E) (Section09_03.powersDefinedWhereSqrtDefined_real E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_of_laws (.complexWithHeads E) (Section09_03.powersDefinedWhereSqrtDefined_complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_complex :
    rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.HoldsForAllExponentsWithHeads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads .complex := by
  refine ⟨by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads, AllHeadsHaveMeaning, Heads.derivative], fun E hE => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads]) hE
  refine ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim, ?_⟩
  intro env hc t h
  simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution, HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    evalWithPowers, evalArgumentsWithPowers, ConditionHoldsWithPrincipalValues, PrincipalDomain.complex,
    substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, rd.dom, rd.val,
    DefinedSomewhere, evalBodiesAsFunctions, evalBodies, eval, evalArguments, Expr.closed] at h ⊢
  let v : ℂ → ℂ := fun x => I.ext.fn "v" [x]
  have dv : DifferentiableAt ℂ v t := h.1.1.2.2.self_of_nhds
  refine ⟨⟨h.2.1, L.eventually_powDefined continuousAt_id h.1.2.2.self_of_nhds, h.2.2⟩, ?_⟩
  intro Φ dΦ
  exact ((dΦ.comp t dv.hasDerivAt).const_mul (env "q")).congr_deriv (by dsimp only [v, I]; ring)

/-- The derivative interpretation and a constant inner function with value 1. -/
noncomputable def negativeExponentialBaseSample : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(Heads.derivative.sym, Heads.derivativeMeaning)] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_instance_complex :
    let r := rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution
    let I := FieldInterpretation.complex.withHeadInterpretation negativeExponentialBaseSample
    let P := PowerExtension.complexWithHeads negativeExponentialBaseSample
    let env : String → ℂ := fun s => if s = "F" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), HasValueOffCuts I P .complex r.varyingVariables (Function.update env "x" x) r.body := by
  simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution, HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, evalWithPowers, evalArgumentsWithPowers,
    ConditionHoldsWithPrincipalValues, PrincipalDomain.complex, intValue?_two_complex, Expr.closed, DefinedSomewhere,
    Defined, DefinedArguments, evalBodiesAsFunctions, eval, evalArguments, negativeExponentialBaseSample,
    FieldInterpretation.withHeadInterpretation, Heads.derivative, Heads.derivativeMeaning, HeadInterpretation.ofList,
    lookupMeaning, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.one_mem_slitPlane]

/-- `a I1 + b q (∫ x^n dx)[x = y]`: the first integral stays an integral over `x`. -/
theorem rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.conditions rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.body rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.result rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.integrals rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_in_second_integral (by decide) fun env hc t h => ?_
  rw [rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution] at h ⊢
  read_powers at h ⊢
  have k := rd.near (f := "y") (h.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)
  have h0 := h.self_of_nhds
  refine ⟨fun v => I.ext.fn "y" [v], _, env "a", env "b" * env "q", k.self_of_nhds, h.mono fun v hv => hv.2.1,
    fun _ => rfl, h.mono fun v hv => hv.1, L.eventually_powDefined continuousAt_id h0.2.2, by ring, .of_forall fun v z₁ z₂ => ?_⟩
  read_powers

theorem rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads]) hE)⟩

end

end OSR.Rubi
