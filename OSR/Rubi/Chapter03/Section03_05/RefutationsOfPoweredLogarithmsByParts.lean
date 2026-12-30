module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.Toolkit.LogarithmCutValues

@[expose] public noncomputable section

/-! A moving principal logarithm obstructs the written integration-by-parts formula. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private def movingLogInterpretation : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (⟨"rubi1", "PolyQ"⟩, Heads.isPolynomialMeaning)] with
    fn := fun name args => if name = "P" then args.headD 0 else 1
    fnDefined := fun _ _ => True }

local macro "moving_log_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, movingLogInterpretation, HeadInterpretation.ofList, lookupMeaning,
    Heads.derivative, Heads.derivativeMeaning, Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
    HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
    DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, assignmentWithIntegralValues,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_neg_one, Complex.cpow_natCast, Complex.cpow_one, intValue?_eq_some_iff] $[$l]?)

private theorem not_continuousAt_weighted_log {W R : ℂ → ℂ} (hW : ContinuousAt W (-1))
    (hR : ContinuousAt R (-1)) (h0 : W (-1) ≠ 0) :
    ¬ ContinuousAt (fun x => W x * Complex.log x - R x) (-1) := by
  intro h
  apply CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
  refine ((h.add hR).div hW h0).congr ?_
  filter_upwards [hW.eventually_ne h0] with x hx
  change (W x * Complex.log x - R x + R x) / W x = Complex.log x
  rw [sub_add_cancel, mul_div_cancel_left₀ _ hx]

private def cutPrimitives (name : String) (x : ℂ) : ℂ := if name = "I1" then 2 + x else -x

private theorem cut_primitives_first : HasDerivAt (cutPrimitives "I1") 1 (-1) := by
  change HasDerivAt (fun x : ℂ => 2 + x) 1 (-1)
  exact (hasDerivAt_id (-1 : ℂ)).const_add 2

private theorem cut_primitives_second : HasDerivAt (cutPrimitives "I2") (-1) (-1) := by
  change HasDerivAt (fun x : ℂ => -x) (-1) (-1)
  exact (hasDerivAt_id (-1 : ℂ)).neg

/-- For `P(x)=x`, `Q=1`, `e=0`, `c=d=n=1`, the logarithm jumps at `x=-1`.
The smooth residual terms do not cancel the jump of the written logarithm. -/
theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts_not_holds_complex :
    ¬ rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.HoldsForAllExponentsWithHeads rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads .complex := by
  let r := rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts
  let E := movingLogInterpretation
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env : String → ℂ := fun name => if name = "e" then 0 else 1
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads := by
    moving_log_simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads, E]
  intro h
  have hOld : SharedIntegralReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c := by
    intro c hc
    simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts] at hc
    rcases hc with rfl | rfl <;> moving_log_simp [I, P, E, env]
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨1, by simp⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) r.body := by
    filter_upwards [eventually_ne_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with v hv
    moving_log_simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, I, P, E, env, hv, Function.update]
    exact Or.inr ⟨1, by simp⟩
  have H := (hOld _ hc _ hF) cutPrimitives (by
    rintro i hi
    simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts] at hi
    rcases hi with rfl | rfl <;> moving_log_simp [I, P, E, env, cutPrimitives, r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts]
    · exact cut_primitives_first
    · exact cut_primitives_second)
  apply not_continuousAt_weighted_log (W := fun z => 2 + z) (R := fun z => -z)
    (by fun_prop) (by fun_prop) (by norm_num)
  have Hc := H.2.2.continuousAt
  moving_log_simp [r, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, I, P, E, env, cutPrimitives, sub_eq_add_neg] at Hc ⊢
  exact Hc

/-- For `Px=x`, `Qx=1` and `c=n=1`, the logarithm jumps at `x=-1`.
The smooth residual terms do not cancel the jump of the written logarithm. -/
theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_not_holds_complex :
    ¬ rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.HoldsForAllExponentsWithHeads rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads .complex := by
  let r := rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts
  let E := movingLogInterpretation
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env : String → ℂ := fun name => if name = "c" ∨ name = "n" ∨ name = "Px1" ∨ name = "Qx0" then 1 else 0
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads := by
    moving_log_simp [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts.heads, E]
  intro h
  have hOld : SharedIntegralReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c := by
    simp [r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) r.body := by
    filter_upwards [eventually_ne_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with v hv
    moving_log_simp [r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts, I, P, E, env, hv, Function.update]
    exact Or.inr ⟨1, by simp⟩
  have H := (hOld _ hc _ hF) cutPrimitives (by
    rintro i hi
    simp [r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts] at hi
    rcases hi with rfl | rfl <;> moving_log_simp [I, P, E, env, cutPrimitives, r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts]
    · exact cut_primitives_first
    · exact cut_primitives_second)
  apply not_continuousAt_weighted_log (W := fun z => 2 + z) (R := fun z => -z)
    (by fun_prop) (by fun_prop) (by norm_num)
  have Hc := H.2.2.continuousAt
  moving_log_simp [r, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts, I, P, E, env, cutPrimitives, sub_eq_add_neg] at Hc ⊢
  exact Hc

end OSR.Rubi
