module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRule044
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public noncomputable section

/-! A non-pole of Gamma can be outside the domain of the written LogGamma residual. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem neg_three_halves_not_pole (n : ℕ) : (-3 / 2 : ℝ) ≠ -(n : ℝ) := by
  intro h
  have hn : 2 * n = 3 := by exact_mod_cast (show (2 : ℝ) * n = 3 by linarith)
  omega

private theorem gamma_neg_three_halves_pos : 0 < Real.Gamma (-3 / 2) := by
  have hp := Real.Gamma_pos_of_pos (show 0 < (1 / 2 : ℝ) by norm_num)
  have h1 := Real.Gamma_add_one (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
  have h2 := Real.Gamma_add_one (show (-3 / 2 : ℝ) ≠ 0 by norm_num)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h1
  rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num] at h2
  linarith

private theorem neg_three_halves_not_complex_pole (n : ℕ) : (-3 / 2 : ℂ) ≠ -(n : ℂ) := by
  intro h
  exact neg_three_halves_not_pole n (by simpa [Complex.div_re] using congrArg Complex.re h)

private def gammaRealWitness : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(Heads.gamma.sym, Heads.gamma.real.get (by rfl)),
      (Heads.logGamma.sym, Heads.logGamma.real.get (by rfl))] with
    fn := fun name _ => if name = "v" then -3 / 2 else 1
    fnDefined := fun _ _ => True }

private def gammaComplexWitness : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(Heads.gamma.sym, Heads.gamma.complex.get (by rfl)),
      (Heads.logGamma.sym, Heads.logGamma.complex.get (by rfl))] with
    fn := fun name _ => if name = "v" then -3 / 2 else 1
    fnDefined := fun _ _ => True }

local macro "gamma_witness_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, gammaRealWitness, gammaComplexWitness, HeadInterpretation.ofList, lookupMeaning,
    Heads.gamma, Heads.logGamma, HeadInterpretation.Admits, HeadInterpretation.GivesMeaning,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    gamma_neg_three_halves_pos, neg_three_halves_not_pole, neg_three_halves_not_complex_pole,
    Complex.Gamma_ne_zero neg_three_halves_not_complex_pole, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.div_im] $[$l]?)

/-- With `u = 1` and `v = -3/2` constant, the source has a value at zero but
`LogGamma(v)` in the second residual does not. -/
theorem rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion_not_holds_real :
    ¬ rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.HoldsForAllExponentsWithHeads rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.heads .real := by
  let r := rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion
  let E := gammaRealWitness
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have hAdm : E.Admits HeadSemantics.real rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.heads := by
    gamma_witness_simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.heads, E]
  intro h
  have hOld : ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := h.2 E hAdm
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c := by
    simp [r, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion]
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update (fun _ => 1) "x" v) r.body := by
    filter_upwards with v
    gamma_witness_simp [r, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion, I, E]
    exact ⟨fun n hn => neg_three_halves_not_pole n (by rw [neg_div, hn]),
      by simpa only [neg_div] using gamma_neg_three_halves_pos⟩
  have hResidual := (hOld _ hc _ hF).1 (r.integrals[1]) (by simp [r, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion]) |>.self_of_nhds
  gamma_witness_simp [r, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion, I, E] at hResidual

/-- With `u = 1` and `v = -3/2` constant, the source has a value at zero but
`LogGamma(v)` in the second residual does not. -/
theorem rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion_not_holds_complex :
    ¬ rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.HoldsForAllExponentsWithHeads rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.heads .complex := by
  let r := rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion
  let E := gammaComplexWitness
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.heads := by
    gamma_witness_simp [rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion.heads, E]
  intro h
  have hOld : ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c := by
    simp [r, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers I P (Function.update (fun _ => 1) "x" v) r.body := by
    filter_upwards with v
    gamma_witness_simp [r, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion, I, E]
    exact ⟨fun n hn => neg_three_halves_not_complex_pole n (by rw [neg_div, hn]),
      by simpa only [neg_div] using Complex.Gamma_ne_zero neg_three_halves_not_complex_pole⟩
  have hResidual := (hOld _ hc _ hF).1 (r.integrals[1]) (by simp [r, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion]) |>.self_of_nhds
  gamma_witness_simp [r, rubi03_05Rule044FunctionTimesLogOfGammaOfFunctionExpansion, I, E] at hResidual

end OSR.Rubi
