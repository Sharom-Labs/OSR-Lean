module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.PowersOfFunctionsOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.RootQuotient

/-!
# Writing a power of `f + g x` with its square root, for every exponent

RUBI 4.16 1.2.1.4 #103 writes `(f + g x)^n` as `(f + g x)^(n + 1/2) / √(f + g x)` for half-integers `n`. Its variants need less:

* `NonIntegerExponent`: every `n` that is not an integer, over ℝ and ℂ without a cut;
* `AwayFromBranchCuts`: every `n`, over ℂ off the cut of the power of `f + g x`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `z^n = z^(n + 1/2) / √z` at a point where the root has a value. -/
theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_integrand_eq_of_root {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → 𝕜) (x : 𝕜)
    (hF : TermIsDefined I P (Function.update env "x" x) rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.body) (N : P.powDefined (env "f" + env "g" * x) (env "n") → I.rootDefined (env "f" + env "g" * x) 2) :
    TermIsDefined I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))) ∧
      exprValue I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))) = exprValue I P (Function.update env "x" x) rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.body := by
  simp only [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "d" = d, env "e" = e, env "a" = a, env "c" = c at hF N ⊢
  have H1 : P.powDefined (f + g * x) n := by simp only [hF]
  have hr := N H1
  have u0 := L.pow.ne_zero _ _ H1
  have r0 : I.root (f + g * x) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨hr, u0⟩).2.2.2
  obtain ⟨h1, h2⟩ := L.alg.add _ n 2⁻¹ H1 (L.root_pow _ 2⁻¹ hr u0)
  rw [L.pow_half _ u0] at h2
  rw [← one_mul (2⁻¹ : 𝕜)] at h1 h2
  rw [h2]
  have h0 := right_ne_zero_of_mul hF.2.2
  have h3 := left_ne_zero_of_mul hF.2.2
  refine ⟨by simp_all, ?_⟩
  field_simp

/-- For every exponent `n` that is not an integer, over ℝ and ℂ: then `f + g x` has a square root wherever its power has a value. -/
def rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent : CalculusRule := { rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting with
  id := rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.id ++ "NonIntegerExponent"
  conditions := [.nint (.var "n")]
  description := "RUBI 4.16 1.2.1.4 #103 for every exponent n that is not an integer" }

theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (N : RootOfNonIntegerPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent.conditions rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent.body rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent.result rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent, AllConditionsHold, ConditionHolds, exprValue, true_and, and_true] at hc
  have h := rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_integrand_eq_of_root L env x hF fun h => N _ _ h hc.2
  exact ⟨⟨h.1, trivial⟩, trivial, by simpa [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, assignmentWithIntegrals, exprValue] using h.2⟩

theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent_holds_real : rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent_holds_of_laws InterpretationLaws.real RootOfNonIntegerPower.real

theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent_holds_complex : rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingNonIntegerExponent_holds_of_laws InterpretationLaws.complex RootOfNonIntegerPower.complex

/-- For every exponent `n`, off the cut of the power of `f + g * x`. For a constant base, `g = 0`, the exponent is not an integer: with a negative constant, no point is off the cut. -/
def rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting with
  id := rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.or (.ne (.var "g") (.int 0)) (.nint (.var "n"))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))]
  description := "RUBI 4.16 1.2.1.4 #103 for every exponent n, off the cut of the power of f + g x" }

/-- The heads `rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting_of_conditions ⟨rfl, rfl, List.cons_ne_nil _ _⟩ ⟨rfl, rfl, by decide⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) (fun E _ => ?_) fun E _ env _ x hF hx => ?_
  · refine branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "g" (branchCutsAreThin_of_moves (by decide)) fun env h0 hc v hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine ⟨by simp [DefinedWithPowers], ?_⟩
    have hn := hc _ (List.mem_singleton_self _)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h0] at hn
    simp [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, DefinedWithPowers, evalWithPowers, h0] at hF
    have hd : (PowerExtension.complexWithHeads E).powDefined (env "f") (env "n") := hF.1
    have h1 : env "f" ∈ Complex.slitPlane := hd.resolve_right fun ⟨_, k, hk⟩ => hn k ((FieldInterpretation.toInt?_eq _ _ _).2 hk)
    simpa [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, evalWithPowers, h0] using h1
  · refine rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting_integrand_eq_of_root (InterpretationLaws.complexWithHeads E) env x hF fun _ => ?_
    exact root_defined_of_mem_slitPlane (by simpa [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, exprValue] using hx)

/-- With `n = 1` and a negative linear term. -/
def rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCutsSample : String → ℝ := fun s => if s = "n" ∨ s = "g" ∨ s = "a" ∨ s = "d" then 1 else if s = "f" then -2 else 0

/-- Over ℝ, at `n = g = a = d = 1`, `f = -2`, the others `0`, and `x = 1`: the integrand is `-1`, and the new one, with the root of `f + g * x = -1`, has no value. -/
theorem rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_not_holds_real : ¬rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| by
  have hP : (PowerExtension.realWithHeads (functionsEqualOne ℝ)).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsEqualOne ℝ)).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have L := InterpretationLaws.realWithHeads (functionsEqualOne ℝ)
  have r1 := (InterpretationLaws.real.root_of_pos 1 one_pos).1
  have r2 := (L.root_sq_eq_and_root_ne_zero ⟨r1, one_ne_zero⟩).2.2.2
  refine not_holdsOffAllCutsWithHeads_nil_real_of_not_reductionAt (functionsEqualOne ℝ) rfl rfl rfl rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCutsSample (t := 1) ?_ ?_ fun h => ?_
  · simp [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCutsSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num), gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv hv'
    have h2 : -2 + v ≠ 0 := by linarith
    have k1 : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by simp⟩
    simp [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCutsSample, DefinedWithPowers, evalWithPowers, hD, hP]
    exact ⟨.inr ⟨h2, k1⟩, r1, .inl r2⟩
  · have h1 := (h.1 _ (List.mem_singleton_self _)).self_of_nhds
    simp [rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewriting, rubi01_02_01_04Version4_16Rule103LinearPowerOverProductOfLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCutsSample, DefinedWithPowers, evalWithPowers] at h1
    have h2 := L.root_sq _ h1.1.1.1
    nlinarith [sq_nonneg ((FieldInterpretation.real.withHeadInterpretation (functionsEqualOne ℝ)).root (-2 + 1) 2)]

end OSR.Rubi
