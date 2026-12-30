module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import OSR.Toolkit.SubstitutionPowers

@[expose] public noncomputable section

/-! # The derivative substitution with an arbitrary constant exponential base -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed operand identities are built in; no extra square-root test is made. -/
def rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted : CalculusRule :=
  { rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution with
    id := "integration.rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted"
    legacyId := none
    conditions := [] }

def rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.heads : List HeadSemantics := rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted_holds_complex :
    rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.heads .complex := by
  refine ⟨by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.heads, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads, AllHeadsHaveMeaning, Heads.derivative], fun E hE => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.heads, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads]) hE
  refine ⟨fun h => (h rfl).elim, fun _ _ _ _ _ h => (List.not_mem_nil h).elim, ?_⟩
  intro env hc t h
  simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution, HasValueOffCuts, ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    evalWithPowers, evalArgumentsWithPowers, PrincipalDomain.complex,
    substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, rd.dom, rd.val,
    DefinedSomewhere, evalBodiesAsFunctions, evalBodies, eval, evalArguments, Expr.closed] at h ⊢
  let v : ℂ → ℂ := fun x => I.ext.fn "v" [x]
  have dv : DifferentiableAt ℂ v t := h.1.1.2.2.self_of_nhds
  refine ⟨⟨h.2.1, L.eventually_powDefined continuousAt_id h.1.2.2.self_of_nhds, h.2.2⟩, ?_⟩
  intro Φ dΦ
  exact ((dΦ.comp t dv.hasDerivAt).const_mul (env "q")).congr_deriv (by dsimp only [v, I]; ring)

private def negativeRealBaseSample : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(Heads.derivative.sym, Heads.derivativeMeaning)] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private def negativeRealBaseParams (s : String) : ℝ := if s = "F" then -1 else 1

local macro "negative_base" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution, negativeRealBaseSample, negativeRealBaseParams, Function.update,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedSomewhere,
    Defined, DefinedArguments, evalBodiesAsFunctions, evalBodies, eval, evalArguments, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, Heads.derivative, Heads.derivativeMeaning, HeadInterpretation.ofList, lookupMeaning,
    PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, substitutedValueAtWithPowers] $[$loc]?)

/-- The source can use a negative base at the constant integer inner value one,
while the residual requires real powers on an interval around one. -/
theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.heads .real := by
  intro h
  have hE : negativeRealBaseSample.Admits HeadSemantics.real rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.heads := by
    simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.heads, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads, negativeRealBaseSample, HeadInterpretation.Admits, HeadInterpretation.GivesMeaning,
      Heads.derivative, Heads.derivativeMeaning, HeadInterpretation.ofList, lookupMeaning]
  have hr := (h.2 negativeRealBaseSample hE) negativeRealBaseParams (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted]) 0 ?_
  · have hd := (hr.1 ("I1", (rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted.integrals.head (by decide)).2) (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionAsPrinted, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution])).2
    negative_base [Expr.closed] at hd
    obtain ⟨y, ⟨hy0, hy1⟩, k, hk⟩ := (((eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).and_frequently
      (frequently_lt_nhds (1 : ℝ))).and_eventually hd.2).exists
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by rwa [← hk])
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by rwa [← hk])
    omega
  · apply Eventually.of_forall
    intro x
    have hi : ∃ k : ℤ, (1 : ℝ) = ↑k := ⟨1, by norm_num⟩
    negative_base [hi]

end OSR.Rubi
