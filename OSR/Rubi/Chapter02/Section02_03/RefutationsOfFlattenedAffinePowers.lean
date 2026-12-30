module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
import OSR.FractionalPower.WithExt
import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower Filter Topology


private def flattenWitness : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(Heads.isPolynomial.sym, Heads.isPolynomialMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

local macro "flatten_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, ConditionHoldsWithPowers, Expr.args,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, evalBodies,
    evalBodiesAsFunctions, eval, Defined, evalArguments, DefinedArguments, Function.update] $[$l]?)

/-- With `d=0`, `e=1`, `k=2`, `m=1/4`, constant `w=F=1` and `c=v0=v1=1`,
the nested power is defined near `x=-1` but the flattened square root is not. -/
theorem rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting_not_holds_real :
    ¬ rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.HoldsForAllExponentsWithHeads rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.heads .real := by
  let E := flattenWitness
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let env : String → ℝ := fun s => if s = "m" then 1/4 else if s = "k" then 2 else if s = "d" then 0 else 1
  have hE : E.Admits HeadSemantics.real rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.heads := by
    simp [rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.heads, flattenWitness, E, HeadInterpretation.Admits, HeadInterpretation.GivesMeaning,
      Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction, HeadInterpretation.ofList, lookupMeaning]
  have hc : ∀ c ∈ rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.conditions, ConditionHoldsWithPowers I P env c := by
    flatten_simp [I, P, E, flattenWitness, env]
    refine ⟨⟨1, by simp⟩, fun k hk => ?_⟩
    have hq := (FieldInterpretation.real.toInt?_eq (1/4 : ℝ) k).1 hk
    have hm : 4 * k = 1 := by exact_mod_cast (show (4 : ℝ) * k = 1 by linarith)
    omega
  have hF : ∀ᶠ x in 𝓝 (-1 : ℝ), DefinedWithPowers I P (Function.update env "x" x) rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.body := by
    filter_upwards [eventually_ne_nhds (show (-1 : ℝ) ≠ 0 by norm_num)] with x hx
    flatten_simp [I, P, E, flattenWitness, env]
    exact ⟨Or.inr ⟨hx, 2, by norm_num⟩, Or.inl (sq_pos_of_ne_zero hx)⟩
  intro h
  have hR := ((h.2 E hE _ hc _ hF).1 rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting.integrals.head! (by simp [rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewriting])).self_of_nhds
  flatten_simp [I, P, E, flattenWitness, env] at hR
  obtain ⟨k, hk⟩ := hR
  have hm : 2 * k = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
  omega

end OSR.Rubi
