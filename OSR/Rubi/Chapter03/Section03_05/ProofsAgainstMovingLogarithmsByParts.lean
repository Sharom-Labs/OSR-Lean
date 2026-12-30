module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmCutValues

@[expose] public noncomputable section

/-! A principal logarithm may be defined at a point without having the derivative used by parts. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private def movingLogInterpretation : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (⟨"osr1", "differentiable"⟩, Heads.differentiable.complex.get (by rfl))] with
    fn := fun _ args => args.headD 0
    fnDefined := fun _ _ => True }

local macro "moving_log_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, movingLogInterpretation, HeadInterpretation.ofList, lookupMeaning,
    Heads.derivative, Heads.derivativeMeaning, Heads.differentiable, Heads.isDifferentiableWhereDefinedMeaning,
    HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
    DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, assignmentWithIntegralValues,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_neg_one, Complex.cpow_one, intValue?_eq_some_iff] $[$l]?)

private theorem not_continuousAt_weighted_log {W R : ℂ → ℂ} (hW : ContinuousAt W (-1))
    (hR : ContinuousAt R (-1)) (h0 : W (-1) ≠ 0) :
    ¬ ContinuousAt (fun x => W x * Complex.log x - R x) (-1) := by
  intro h
  apply CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
  refine ((h.add hR).div hW h0).congr ?_
  filter_upwards [hW.eventually_ne h0] with x hx
  change (W x * Complex.log x - R x + R x) / W x = Complex.log x
  rw [sub_add_cancel, mul_div_cancel_left₀ _ hx]

/-- Take `u(x) = x` at `x = -1`: the residual can have an antiderivative, but
subtracting it from the weighted logarithm does not remove the latter's jump. -/
theorem rubi03_05Rule032LogOfFunctionReduction_not_holds_complex :
    ¬ rubi03_05Rule032LogOfFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule032LogOfFunctionReduction.heads .complex := by
  let r := rubi03_05Rule032LogOfFunctionReduction
  let E := movingLogInterpretation
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule032LogOfFunctionReduction.heads := by
    moving_log_simp [r, rubi03_05Rule032LogOfFunctionReduction.heads, E]
  intro h
  have hOld : ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c := by
    intro c hc
    simp [r, rubi03_05Rule032LogOfFunctionReduction] at hc
    subst c
    moving_log_simp [I, P, E]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update (fun _ => 1) "x" v) r.body := by
    filter_upwards [eventually_ne_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with v hv
    moving_log_simp [r, rubi03_05Rule032LogOfFunctionReduction, I, P, E, hv]
  have H := (hOld _ hc _ hF).2 (fun _ x => x) (by
    rintro i hi
    simp [r, rubi03_05Rule032LogOfFunctionReduction] at hi
    subst i
    moving_log_simp [I, P, E]
    exact hasDerivAt_id _)
  apply not_continuousAt_weighted_log (W := id) (R := id) continuousAt_id continuousAt_id (by norm_num)
  have Hc := H.2.continuousAt
  moving_log_simp [r, rubi03_05Rule032LogOfFunctionReduction, I, P, E, sub_eq_add_neg] at Hc ⊢
  exact Hc

/-- Take `a = 3`, `b = 1`, and `u(x) = x` at `x = -1`. The nonzero
logarithm of the affine divisor is smooth there, leaving the jump of `log u`. -/
theorem rubi03_05Rule033LogOfFunctionOverLinearReduction_not_holds_complex :
    ¬ rubi03_05Rule033LogOfFunctionOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_05Rule033LogOfFunctionOverLinearReduction.heads .complex := by
  let r := rubi03_05Rule033LogOfFunctionOverLinearReduction
  let E := movingLogInterpretation
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule033LogOfFunctionOverLinearReduction.heads := by
    moving_log_simp [r, rubi03_05Rule033LogOfFunctionOverLinearReduction.heads, E]
  let env : String → ℂ := fun name => if name = "a" then 3 else 1
  intro h
  have hOld : ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c := by
    intro c hc
    simp [r, rubi03_05Rule033LogOfFunctionOverLinearReduction] at hc
    rcases hc with rfl | rfl <;> moving_log_simp [I, P, E, env]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) r.body := by
    have ha : ContinuousAt (fun z : ℂ => 3 + z) (-1) := by fun_prop
    filter_upwards [eventually_ne_nhds (show (-1 : ℂ) ≠ 0 by norm_num),
      ha.eventually_ne (show (3 : ℂ) + -1 ≠ 0 by norm_num)] with v hv ha
    moving_log_simp [r, rubi03_05Rule033LogOfFunctionOverLinearReduction, I, P, E, env, hv, ha]
  let R (z : ℂ) := -Complex.log 2 * z
  have H := (hOld _ hc _ hF).2 (fun _ => R) (by
    rintro i hi
    simp [r, rubi03_05Rule033LogOfFunctionOverLinearReduction] at hi
    subst i
    moving_log_simp [I, P, E, env]
    simpa [R] using (hasDerivAt_id (-1 : ℂ)).const_mul (-Complex.log 2))
  have hd : HasDerivAt Complex.log (2 : ℂ)⁻¹ 2 :=
    Complex.hasDerivAt_log (by norm_num [Complex.slitPlane])
  have hw : ContinuousAt (fun z : ℂ => Complex.log (3 + z)) (-1) := by
    have hc : ContinuousAt (fun z : ℂ => 3 + z) (-1) := by fun_prop
    exact (show ContinuousAt Complex.log ((fun z : ℂ => 3 + z) (-1)) by norm_num; exact hd.continuousAt).comp hc
  have h2 : Complex.log (2 : ℂ) ≠ 0 := by
    intro he
    have h := Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)
    rw [he, Complex.exp_zero] at h
    norm_num at h
  apply not_continuousAt_weighted_log (W := fun z => Complex.log (3 + z)) (R := R) hw (by dsimp [R]; fun_prop) (by rwa [show (3 : ℂ) + -1 = 2 by norm_num])
  have Hc := H.2.continuousAt
  moving_log_simp [r, rubi03_05Rule033LogOfFunctionOverLinearReduction, I, P, E, env, sub_eq_add_neg] at Hc ⊢
  exact Hc

end OSR.Rubi
