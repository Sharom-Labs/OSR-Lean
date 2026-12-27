module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules003To046
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.PowersOfFunctionsOutOfSums

/-!
# Moving a power of a function out of a power of a sum, for every exponent

Rubi 4.17.3.0 9.3 #12 writes `u(x)^m (a u(x)^n + v(x))^p w(x)` as `u(x)^(m + n p) (a + u(x)^(-n) v(x))^p w(x)` for integers `p`. Its variants are for other
exponents, too, and for all functions `u`, `v` and `w`, over ℝ:

* `WithoutSignChange`: where the power that is moved keeps its sign;
* `AbsoluteBases`: for every `p` that is not an integer, with absolute values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule under any conditions for which the power of `y` moves out of the power of the sum. -/
theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hM : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ y w : 𝕜, P.powDefined y (env "m") → P.powDefined y (env "n") → PowerMovesOut P y (env "n") w (env "p")) :
    ReductionHoldsForAllExponents I P "x" cs rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.body rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.result rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hM := hM env hc
  simp only [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have hm : P.powDefined (I.ext.fn "u" [x]) (env "m") := by tauto
  have hn : P.powDefined (I.ext.fn "u" [x]) (env "n") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_mul_pow_neg hn
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "u" [x]) (env "n") + I.ext.fn "v" [x]) (env "p") := by tauto
  have hs : env "a" * P.pow (I.ext.fn "u" [x]) (env "n") + I.ext.fn "v" [x] = P.pow (I.ext.fn "u" [x]) (env "n") * (env "a" + P.pow (I.ext.fn "u" [x]) (-1 * env "n") * I.ext.fn "v" [x]) := by linear_combination -(I.ext.fn "v" [x]) * e1
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM _ _ hm hn hv
  obtain ⟨g1, g2⟩ := L.alg.add _ _ _ hm f1
  refine ⟨by tauto, ?_⟩
  rw [g2]
  linear_combination -(P.pow (I.ext.fn "u" [x]) (env "m") * I.ext.fn "w" [x]) * f3

/-- Over ℝ: the power of `u(x)` moves out where `u(x) > 0`, or where its sign does not matter. -/
def rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange : CalculusRule := { rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting with
  id := rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "m")) (.or (.nint (.var "n")) (.or (.int (.var "p")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))),
    .or (.nint (.var "m")) (.or (.nint (.var "n")) (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))))))]
  description := "Rubi 4.17.3.0 9.3 #12 for every exponent p for which the powers of u(x) keep their sign" }

/-- The heads `rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange` uses, with their registered meanings. -/
def rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange.heads : List HeadSemantics := []

theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange_holds_real : rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_of_moves L ?_
  intro env hc y w hm h0 hv
  simp only [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and, and_true, Int.cast_ofNat, zpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hy : (∃ k : ℤ, env "p" = k) ∨ 0 < y ∨ (∃ j : ℤ, env "n" = 2 * j) ∧ ∃ j : ℤ, env "n" * env "p" = 2 * j := by
    rcases hc1 with h | h | h | ⟨-, j, hj⟩
    · exact .inr (.inl (pos_of_noninteger_power hm h))
    · exact .inr (.inl (pos_of_noninteger_power h0 h))
    · exact .inl h
    · rcases hc2 with h | h | h | ⟨-, k, hk⟩
      · exact .inr (.inl (pos_of_noninteger_power hm h))
      · exact .inr (.inl (pos_of_noninteger_power h0 h))
      · exact .inl h
      · exact .inr (.inr ⟨⟨j, by linear_combination 2 * hj⟩, k, by linear_combination 2 * hk⟩)
  exact powerMovesOut_real_values h0 hy hv

/-- For an exponent `p` that is not an integer, over ℝ: the powers of the absolute values, also where `u(x)` is negative. -/
def rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases : CalculusRule := { rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting with
  id := rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "m")) (.pow (.app1 .abs (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.var "n"))) (.fn "v" (.args [(.var "x")]))))) (.var "p"))) (.fn "w" (.args [(.var "x")]))))]
  description := "Rubi 4.17.3.0 9.3 #12 for an exponent p that is not an integer, with absolute values" }

/-- The heads `rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases` uses, with their registered meanings. -/
def rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ env : String → 𝕜, (¬∃ k : ℤ, env "p" = k) → ∀ y w : 𝕜, P.powDefined y (env "n") → P.powDefined (P.pow y (env "n") * w) (env "p") →
      P.powDefined (I.fn .abs y) (env "n" * env "p") ∧ P.powDefined (I.fn .abs w) (env "p") ∧
        P.pow (P.pow y (env "n") * w) (env "p") = P.pow (I.fn .abs y) (env "n" * env "p") * P.pow (I.fn .abs w) (env "p")) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.conditions rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.body rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.result rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hm : P.powDefined (I.ext.fn "u" [x]) (env "m") := by tauto
  have hn : P.powDefined (I.ext.fn "u" [x]) (env "n") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_mul_pow_neg hn
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "u" [x]) (env "n") + I.ext.fn "v" [x]) (env "p") := by tauto
  have hs : env "a" * P.pow (I.ext.fn "u" [x]) (env "n") + I.ext.fn "v" [x] = P.pow (I.ext.fn "u" [x]) (env "n") * (env "a" + P.pow (I.ext.fn "u" [x]) (-1 * env "n") * I.ext.fn "v" [x]) := by linear_combination -(I.ext.fn "v" [x]) * e1
  rw [hs] at hv ⊢
  obtain ⟨g1, g2, g3⟩ := hM env hc _ _ hn hv
  have g4 := ha (I.ext.fn "u" [x])
  have g5 := ha (env "a" + P.pow (I.ext.fn "u" [x]) (-1 * env "n") * I.ext.fn "v" [x])
  refine ⟨by tauto, ?_⟩
  linear_combination -(P.pow (I.ext.fn "u" [x]) (env "m") * I.ext.fn "w" [x]) * g3

theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases_holds_real : rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.heads],
    fun E _ => rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases_holds_of_absolute_values (InterpretationLaws.realWithHeads E) (fun _ => trivial) fun env hc y w h1 h2 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := real_pow_mul_eq_abs (p := env "p") h1 (pos_of_noninteger_power h2 hc)
  exact ⟨.inl f1, .inl f2, f3⟩

/-- With `n = 4` and `p = 1/2`, `(y^4)^(1/2)` is the integrand. -/
def rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingSample : String → ℂ := fun s => if s = "a" then 1 else if s = "n" then 4 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `a = 1`, `n = 4`, `p = 1/2`, `m = 0`, with `u(x) = x`, `v(x) = 0`, `w(x) = 1`, and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange_not_holds_complex : ¬rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).ext.fn n l = (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ)) rfl rfl rfl rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingSample (t := 1 + 2 * Complex.I) ?_ ?_ ?_
  · have k1 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))) rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingSample (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 2 (by norm_num [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    have k2 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))) rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingSample (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 1 (by norm_num [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    simp only [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange, List.forall_mem_cons]
    exact ⟨.inr (.inr (.inr k1)), .inr (.inr (.inr k2)), by simp⟩
  · filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
    simp [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', h.1, h.2]
    have i4 : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    have i0 : ∃ k : ℤ, (0 : ℂ) = k := ⟨0, by norm_num⟩
    tauto
  · refine not_reductionAt_of_value_ne (by decide) ?_
    have e : (4 : ℂ) * 2⁻¹ = 2 := by norm_num
    simp [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingWithoutSignChange, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, e]
    exact fourth_power_root_ne

/-- With `n = 1` and `p = 1/2`, the root of `y` is the integrand. -/
def rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "a" ∨ s = "n" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `a = n = 1`, `p = 1/2`, `m = 0`, with `u(x) = x`, `v(x) = 0`, `w(x) = 1`, and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases_not_holds_complex : ¬rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).ext.fn n l = (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  have ha : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ))).fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun n z => if n = "u" then z else if n = "w" then 1 else 0 : String → ℂ → ℂ)) rfl rfl rfl rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBasesSample (t := Complex.I) ?_ ?_ ?_
  · simp [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBasesSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', hv]
  · refine not_reductionAt_of_value_ne (by decide) ?_
    simp [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBases, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewritingAbsoluteBasesSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, ha]
    exact one_ne_root_I

end OSR.Rubi
