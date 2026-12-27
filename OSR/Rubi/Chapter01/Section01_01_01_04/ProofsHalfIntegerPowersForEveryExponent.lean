module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear
public import OSR.Toolkit.PowersOfFunctionsOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.RootQuotient

/-!
# Writing a power of `c + d x` with its square root, for every exponent

Rubi 4.17.3.0 1.1.1.4 #41 and RUBI 4.16 1.1.1.4 #39 write `(c + d x)^n` as `(c + d x)^(n + 1/2) / √(c + d x)` for half-integers `n`. Their variants need less:

* `NonIntegerExponent`: every `n` that is not an integer, over ℝ and ℂ without a cut;
* `AwayFromBranchCuts`: every `n`, over ℂ off the cut of the power of `c + d x`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `z^n = z^(n + 1/2) / √z` at a point where the root has a value. -/
theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_integrand_eq_of_root {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → 𝕜) (x : 𝕜)
    (hF : TermIsDefined I P (Function.update env "x" x) rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.body) (N : P.powDefined (env "c" + env "d" * x) (env "n") → I.rootDefined (env "c" + env "d" * x) 2) :
    TermIsDefined I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) ∧
      exprValue I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) = exprValue I P (Function.update env "x" x) rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.body := by
  simp only [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hF N ⊢
  have H1 : P.powDefined (c + d * x) n := by simp only [hF]
  have hr := N H1
  have u0 := L.pow.ne_zero _ _ H1
  have r0 : I.root (c + d * x) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨hr, u0⟩).2.2.2
  obtain ⟨h1, h2⟩ := L.alg.add _ n 2⁻¹ H1 (L.root_pow _ 2⁻¹ hr u0)
  rw [L.pow_half _ u0] at h2
  rw [← one_mul (2⁻¹ : 𝕜)] at h1 h2
  rw [h2]
  have h0 := right_ne_zero_of_mul hF.2.2
  have h3 := left_ne_zero_of_mul hF.2.2
  refine ⟨by simp_all, ?_⟩
  field_simp

/-- For every exponent `n` that is not an integer, over ℝ and ℂ: then `c + d x` has a square root wherever its power has a value. -/
def rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent : CalculusRule := { rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting with
  id := rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.id ++ "NonIntegerExponent"
  conditions := [.nint (.var "n")]
  description := "Rubi 4.17.3.0 1.1.1.4 #41 for every exponent n that is not an integer" }

theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (N : RootOfNonIntegerPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.conditions rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.body rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.result rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent, AllConditionsHold, ConditionHolds, exprValue, true_and, and_true] at hc
  have h := rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_integrand_eq_of_root L env x hF fun h => N _ _ h hc.2
  exact ⟨⟨h.1, trivial⟩, trivial, by simpa [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting, assignmentWithIntegrals, exprValue] using h.2⟩

theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_real : rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.HoldsForAllExponents .real := rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_of_laws InterpretationLaws.real RootOfNonIntegerPower.real

theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_complex : rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_of_laws InterpretationLaws.complex RootOfNonIntegerPower.complex

/-- For every exponent `n`, off the cut of the power of `c + d * x`. For a constant base, `d = 0`, the exponent is not an integer: with a negative constant, no point is off the cut. -/
def rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting with
  id := rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.or (.ne (.var "d") (.int 0)) (.nint (.var "n"))]
  offCutComplex := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  description := "Rubi 4.17.3.0 1.1.1.4 #41 for every exponent n, off the cut of the power of c + d x" }

/-- The heads `rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts_holds_complex : rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting_of_conditions ⟨rfl, rfl, List.cons_ne_nil _ _⟩ ⟨rfl, rfl, by decide⟩
    (by simp [AllHeadsHaveMeaning, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.heads]) (fun E _ => ?_) fun E _ env _ x hF hx => ?_
  · refine branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "d" (branchCutsAreThin_of_moves (by decide)) fun env h0 hc v hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine ⟨by simp [DefinedWithPowers], ?_⟩
    have hn := hc _ (List.mem_singleton_self _)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h0] at hn
    simp [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting, DefinedWithPowers, evalWithPowers, h0] at hF
    have hd : (PowerExtension.complexWithHeads E).powDefined (env "c") (env "n") := hF.1.2
    have h1 : env "c" ∈ Complex.slitPlane := hd.resolve_right fun ⟨_, k, hk⟩ => hn k ((FieldInterpretation.toInt?_eq _ _ _).2 hk)
    simpa [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting, evalWithPowers, h0] using h1
  · refine rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_integrand_eq_of_root (InterpretationLaws.complexWithHeads E) env x hF fun _ => ?_
    exact root_defined_of_mem_slitPlane (by simpa [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting, exprValue] using hx)

/-- With `n = 1` and a negative linear term. -/
def rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample : String → ℝ := fun s => if s = "n" ∨ s = "d" ∨ s = "a" ∨ s = "e" ∨ s = "g" then 1 else if s = "c" then -2 else 0

/-- Over ℝ, at `n = d = a = e = g = 1`, `c = -2`, the others `0`, and `x = 1`: the integrand is `-1`, and the new one, with the root of `c + d * x = -1`, has no value. -/
theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts_not_holds_real : ¬rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| by
  have hP : (PowerExtension.realWithHeads (functionsEqualOne ℝ)).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsEqualOne ℝ)).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have L := InterpretationLaws.realWithHeads (functionsEqualOne ℝ)
  have r1 := (InterpretationLaws.real.root_of_pos 1 one_pos).1
  have r2 := (L.root_sq_eq_and_root_ne_zero ⟨r1, one_ne_zero⟩).2.2.2
  refine not_holdsOffAllCutsWithHeads_nil_real_of_not_reductionAt (functionsEqualOne ℝ) rfl rfl rfl rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample (t := 1) ?_ ?_ fun h => ?_
  · simp [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num), gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv hv'
    have h2 : -2 + v ≠ 0 := by linarith
    have k1 : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by simp⟩
    simp [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample, DefinedWithPowers, evalWithPowers, hD, hP]
    exact ⟨.inr ⟨h2, k1⟩, r1, .inl r2⟩
  · have h1 := (h.1 _ (List.mem_singleton_self _)).self_of_nhds
    simp [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting, rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample, DefinedWithPowers, evalWithPowers] at h1
    have h2 := L.root_sq _ h1.1.1.1
    nlinarith [sq_nonneg ((FieldInterpretation.real.withHeadInterpretation (functionsEqualOne ℝ)).root (-2 + 1) 2)]

/-- `z^n = z^(n + 1/2) / √z` at a point where the root has a value. -/
theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_integrand_eq_of_root {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (env : String → 𝕜) (x : 𝕜)
    (hF : TermIsDefined I P (Function.update env "x" x) rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.body) (N : P.powDefined (env "c" + env "d" * x) (env "n") → I.rootDefined (env "c" + env "d" * x) 2) :
    TermIsDefined I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) ∧
      exprValue I P (Function.update env "x" x) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))) = exprValue I P (Function.update env "x" x) rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.body := by
  simp only [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hF N ⊢
  have H1 : P.powDefined (c + d * x) n := by simp only [hF]
  have hr := N H1
  have u0 := L.pow.ne_zero _ _ H1
  have r0 : I.root (c + d * x) 2 ≠ 0 := (L.root_sq_eq_and_root_ne_zero ⟨hr, u0⟩).2.2.2
  obtain ⟨h1, h2⟩ := L.alg.add _ n 2⁻¹ H1 (L.root_pow _ 2⁻¹ hr u0)
  rw [L.pow_half _ u0] at h2
  rw [← one_mul (2⁻¹ : 𝕜)] at h1 h2
  rw [h2]
  have h0 := right_ne_zero_of_mul hF.2.2
  have h3 := left_ne_zero_of_mul hF.2.2
  refine ⟨by simp_all, ?_⟩
  field_simp

/-- For every exponent `n` that is not an integer, over ℝ and ℂ: then `c + d x` has a square root wherever its power has a value. -/
def rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent : CalculusRule := { rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting with
  id := rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.id ++ "NonIntegerExponent"
  conditions := [.nint (.var "n")]
  description := "RUBI 4.16 1.1.1.4 #39 for every exponent n that is not an integer" }

theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (N : RootOfNonIntegerPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.conditions rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.body rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.result rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent, AllConditionsHold, ConditionHolds, exprValue, true_and, and_true] at hc
  have h := rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_integrand_eq_of_root L env x hF fun h => N _ _ h hc.2
  exact ⟨⟨h.1, trivial⟩, trivial, by simpa [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting, assignmentWithIntegrals, exprValue] using h.2⟩

theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_real : rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_of_laws InterpretationLaws.real RootOfNonIntegerPower.real

theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_complex : rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingNonIntegerExponent_holds_of_laws InterpretationLaws.complex RootOfNonIntegerPower.complex

/-- For every exponent `n`, off the cut of the power of `c + d * x`. For a constant base, `d = 0`, the exponent is not an integer: with a negative constant, no point is off the cut. -/
def rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting with
  id := rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.or (.ne (.var "d") (.int 0)) (.nint (.var "n"))]
  offCutComplex := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]
  description := "RUBI 4.16 1.1.1.4 #39 for every exponent n, off the cut of the power of c + d x" }

/-- The heads `rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts_holds_complex : rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting_of_conditions ⟨rfl, rfl, List.cons_ne_nil _ _⟩ ⟨rfl, rfl, by decide⟩
    (by simp [AllHeadsHaveMeaning, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.heads]) (fun E _ => ?_) fun E _ env _ x hF hx => ?_
  · refine branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "d" (branchCutsAreThin_of_moves (by decide)) fun env h0 hc v hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    refine ⟨by simp [DefinedWithPowers], ?_⟩
    have hn := hc _ (List.mem_singleton_self _)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h0] at hn
    simp [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting, DefinedWithPowers, evalWithPowers, h0] at hF
    have hd : (PowerExtension.complexWithHeads E).powDefined (env "c") (env "n") := hF.1.2
    have h1 : env "c" ∈ Complex.slitPlane := hd.resolve_right fun ⟨_, k, hk⟩ => hn k ((FieldInterpretation.toInt?_eq _ _ _).2 hk)
    simpa [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting, evalWithPowers, h0] using h1
  · refine rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_integrand_eq_of_root (InterpretationLaws.complexWithHeads E) env x hF fun _ => ?_
    exact root_defined_of_mem_slitPlane (by simpa [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting, exprValue] using hx)

/-- With `n = 1` and a negative linear term. -/
def rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample : String → ℝ := fun s => if s = "n" ∨ s = "d" ∨ s = "a" ∨ s = "e" ∨ s = "g" then 1 else if s = "c" then -2 else 0

/-- Over ℝ, at `n = d = a = e = g = 1`, `c = -2`, the others `0`, and `x = 1`: the integrand is `-1`, and the new one, with the root of `c + d * x = -1`, has no value. -/
theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts_not_holds_real : ¬rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| by
  have hP : (PowerExtension.realWithHeads (functionsEqualOne ℝ)).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsEqualOne ℝ)).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have L := InterpretationLaws.realWithHeads (functionsEqualOne ℝ)
  have r1 := (InterpretationLaws.real.root_of_pos 1 one_pos).1
  have r2 := (L.root_sq_eq_and_root_ne_zero ⟨r1, one_ne_zero⟩).2.2.2
  refine not_holdsOffAllCutsWithHeads_nil_real_of_not_reductionAt (functionsEqualOne ℝ) rfl rfl rfl rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample (t := 1) ?_ ?_ fun h => ?_
  · simp [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num), gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with v hv hv'
    have h2 : -2 + v ≠ 0 := by linarith
    have k1 : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by simp⟩
    simp [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample, DefinedWithPowers, evalWithPowers, hD, hP]
    exact ⟨.inr ⟨h2, k1⟩, r1, .inl r2⟩
  · have h1 := (h.1 _ (List.mem_singleton_self _)).self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCuts, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting, rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewritingAwayFromBranchCutsSample, DefinedWithPowers, evalWithPowers] at h1
    have h2 := L.root_sq _ h1.1.1.1
    nlinarith [sq_nonneg ((FieldInterpretation.real.withHeadInterpretation (functionsEqualOne ℝ)).root (-2 + 1) 2)]

end OSR.Rubi
