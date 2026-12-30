module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
import OSR.FractionalPower.WithExt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower Filter Topology


private def eiWitness : HeadInterpretation ℝ :=
  HeadInterpretation.ofList [(Heads.expIntegralEi.sym, Heads.expIntegralEi.real.get (by rfl))]

local macro "ei_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, ConditionHoldsWithPowers, Expr.args,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, HeadInterpretation.ofList, lookupMeaning, Heads.expIntegralEi,
    Function.update] $[$l]?)

/-- At `x=-1`, take `m=n=2`, `b=1/4`, and `a=c=d=e=1`.
The source exists near the point, but the written residual takes a half-integer
power of the negative coordinate. -/
theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_not_holds_real :
    ¬ rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.HoldsForAllExponentsWithHeads rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads .real := by
  let E := eiWitness
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let env : String → ℝ := fun s => if s = "b" then 1/4 else if s = "m" ∨ s = "n" then 2 else 1
  have hE : E.Admits HeadSemantics.real rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads := by
    simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.heads, eiWitness, E, HeadInterpretation.Admits, HeadInterpretation.GivesMeaning,
      Heads.expIntegralEi, HeadInterpretation.ofList, lookupMeaning]
  have hc : ∀ c ∈ rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.conditions, ConditionHoldsWithPowers I P env c := by
    ei_simp [I, P, E, eiWitness, env]
  have hF : ∀ᶠ x in 𝓝 (-1 : ℝ), DefinedWithPowers I P (Function.update env "x" x) rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.body := by
    have hU : ContinuousAt (fun x : ℝ => 1 + 1/4 * Real.log (x ^ 2)) (-1) := by
      exact continuousAt_const.add (continuousAt_const.mul ((continuousAt_id.pow 2).log (by norm_num)))
    have hne := hU.eventually_ne (show (1 : ℝ) + 1/4 * Real.log ((-1 : ℝ)^2) ≠ 0 by norm_num)
    filter_upwards [hne, eventually_ne_nhds (show (-1 : ℝ) ≠ 0 by norm_num)] with x hx hx0
    ei_simp [I, P, E, eiWitness, env]
    have hpow : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, (2 : ℝ) = k := Or.inr ⟨hx0, 2, by norm_num⟩
    exact ⟨hpow, ⟨hpow, sq_pos_of_ne_zero hx0⟩, by simpa [Real.log_pow] using hx⟩
  intro h
  have hR := ((h.2 E hE _ hc _ hF).1 rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.integrals.head! (by simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction])).self_of_nhds
  ei_simp [I, P, E, eiWitness, env] at hR
  obtain ⟨k, hk⟩ := hR.1
  have hm : 2 * k = 5 := by exact_mod_cast (show (2 : ℝ) * k = 5 by linarith)
  omega

end OSR.Rubi
