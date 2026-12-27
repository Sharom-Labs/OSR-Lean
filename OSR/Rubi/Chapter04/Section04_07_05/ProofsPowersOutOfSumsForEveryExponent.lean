module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules074To076
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.PowersOfFunctionsOutOfSums

/-!
# Moving a power of a function out of a power of a sum, for every exponent

Rubi 4.17.3.0 4.7.5 #74, #75 and #76 write `(a F(y)^p + b F(y)^q + …)^n` as `F(y)^(n p) (a + b F(y)^(q - p) + …)^n` for integers `n`. Their variants are for other exponents, too:

* `WithoutSignChange`: over ℝ, where the power that is moved keeps its sign;
* `AbsoluteBases`: over ℝ for every exponent that is not an integer, with absolute values;
* `NonnegativeCoefficients`: over ℝ and ℂ for coefficients that are not negative and exponents between -1 and 1, one of them not an integer.

The other factor is an arbitrary function of `x`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule under any conditions for which the power of `y` moves out of the power of the sum. -/
theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hM : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ y : 𝕜, P.powDefined y (env "p") → P.powDefined y (env "q") →
      PowerMovesOut P y (env "p") (env "a" + env "b" * P.pow y (env "q" + -1 * env "p")) (env "n")) :
    ReductionHoldsForAllExponents I P "x" cs rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.body rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.result rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hM := hM env hc
  simp only [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") := by tauto
  have h1 : P.powDefined (I.ext.fn "F" [env "c" + env "d" * x]) (env "q") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q")) (env "n") := by tauto
  have hs : env "a" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q") = P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") * (env "a" + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q" + -1 * env "p")) := by rw [e1]; ring
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM _ h0 h1 hv
  rw [mul_comm (env "p") (env "n")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "u" [x]) * f3

/-- Over ℝ for every exponent `n`, if the power of `F(c + d x)` that is taken out does not change its sign: one of the exponents is not an integer, or `p` and `n p` are even. -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange : CalculusRule := { rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "p")) (.or (.nint (.var "q")) (.or (.int (.var "n")) (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))))),
    .or (.nint (.var "p")) (.or (.nint (.var "q")) (.or (.int (.var "n")) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))))))]
  description := "Rubi 4.17.3.0 4.7.5 #74 for every exponent n for which the powers of F(c + d x) keep their sign" }

/-- The heads `rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange` uses, with their registered meanings. -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads : List HeadSemantics := []

theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange_holds_real : rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves L ?_
  intro env hc y h0 h1 hv
  simp only [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and, and_true, Int.cast_ofNat, zpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hy : (∃ k : ℤ, env "n" = k) ∨ 0 < y ∨ (∃ j : ℤ, env "p" = 2 * j) ∧ ∃ j : ℤ, env "p" * env "n" = 2 * j := by
    rcases hc1 with h | h | h | ⟨-, j, hj⟩
    · exact .inr (.inl (pos_of_noninteger_power h0 h))
    · exact .inr (.inl (pos_of_noninteger_power h1 h))
    · exact .inl h
    · rcases hc2 with h | h | h | ⟨-, k, hk⟩
      · exact .inr (.inl (pos_of_noninteger_power h0 h))
      · exact .inr (.inl (pos_of_noninteger_power h1 h))
      · exact .inl h
      · exact .inr (.inr ⟨⟨j, by linear_combination 2 * hj⟩, k, by linear_combination 2 * hk⟩)
  exact powerMovesOut_real_values h0 hy hv

/-- For an exponent `n` that is not an integer, over ℝ: the powers of the absolute values, also where the base is negative. -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases : CalculusRule := { rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "n")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))))))) (.var "n"))))]
  description := "Rubi 4.17.3.0 4.7.5 #74 for an exponent n that is not an integer, with absolute values" }

/-- The heads `rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases` uses, with their registered meanings. -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ env : String → 𝕜, (¬∃ k : ℤ, env "n" = k) → ∀ y w : 𝕜, P.powDefined y (env "p") → P.powDefined (P.pow y (env "p") * w) (env "n") →
      P.powDefined (I.fn .abs y) (env "n" * env "p") ∧ P.powDefined (I.fn .abs w) (env "n") ∧
        P.pow (P.pow y (env "p") * w) (env "n") = P.pow (I.fn .abs y) (env "n" * env "p") * P.pow (I.fn .abs w) (env "n")) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.conditions rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.body rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.result rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have h0 : P.powDefined (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") := by tauto
  have h1 : P.powDefined (I.ext.fn "F" [env "c" + env "d" * x]) (env "q") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q")) (env "n") := by tauto
  have hs : env "a" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q") = P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "p") * (env "a" + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q" + -1 * env "p")) := by rw [e1]; ring
  rw [hs] at hv ⊢
  obtain ⟨g1, g2, g3⟩ := hM env hc _ _ h0 hv
  have g4 := ha (I.ext.fn "F" [env "c" + env "d" * x])
  have g5 := ha (env "a" + env "b" * P.pow (I.ext.fn "F" [env "c" + env "d" * x]) (env "q" + -1 * env "p"))
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "u" [x]) * g3

theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_real : rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads],
    fun E _ => rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_of_absolute_values (InterpretationLaws.realWithHeads E) (fun _ => trivial) fun env hc y w h1 h2 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := real_pow_mul_eq_abs (p := env "n") h1 (pos_of_noninteger_power h2 hc)
  rw [mul_comm (env "p") (env "n")] at f3
  exact ⟨.inl f1, .inl f2, f3⟩

/-- For every exponent `n`, over ℝ and ℂ without a cut, for coefficients that are not negative and exponents of `F(c + d x)` between -1 and 1, one of them not an integer. -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients : CalculusRule := { rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "NonnegativeCoefficients"
  conditions := [.or (.nint (.var "p")) (.nint (.var "q")),
    .ge (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "p") (.int (-1)),
    .ge (.var "q") (.var "p"),
    .ge (.int 1) (.var "q"),
    .ge (.app2 .add (.var "p") (.int 1)) (.var "q")]
  description := "Rubi 4.17.3.0 4.7.5 #74 for every exponent n, for coefficients that are not negative and exponents of F(c + d x) between -1 and 1 that are not all integers" }

/-- The heads `rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients` uses, with their registered meanings. -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads : List HeadSemantics := []

theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients_holds_real : rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.HoldsForAllExponentsWithHeads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads], fun E _ => rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves (InterpretationLaws.realWithHeads E) ?_⟩
  intro env hc y h0 h1 hv
  simp only [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and] at hc
  have hy : 0 < y := by
    rcases hc.1 with h | h
    · exact pos_of_noninteger_power h0 h
    · exact pos_of_noninteger_power h1 h
  exact powerMovesOut_real_values h0 (.inr (.inl hy)) hv

theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients_holds_complex : rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.HoldsForAllExponentsWithHeads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads], fun E _ => rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves (InterpretationLaws.complexWithHeads E) ?_⟩
  intro env hc y h0 h1 hv
  simp [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] at hc
  obtain ⟨hn, ka, kb, hr, sq1, sq2, sq3⟩ := hc
  have hy : y ∈ Complex.slitPlane := by
    by_contra h
    have h' : ∀ {e : ℂ}, (PowerExtension.complexWithHeads E).powDefined y e → ∃ k : ℤ, e = k := fun h1 => (h1.resolve_left h).2
    rcases hn with h | h
    · obtain ⟨k, hk⟩ := h' h0; exact h k hk
    · obtain ⟨k, hk⟩ := h' h1; exact h k hk
  replace ka : 0 ≤ (env "a").re ∧ (env "a").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge ka rfl
  replace kb : 0 ≤ (env "b").re ∧ (env "b").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kb rfl
  obtain ⟨hr1, hr2⟩ := im_eq_and_re_le_of_ge hr (by simp)
  simp only [Complex.neg_re, Complex.one_re] at hr2
  have u0 := Complex.slitPlane_ne_zero hy
  obtain ⟨tq1, tq2⟩ := im_eq_and_re_le_of_ge sq1 hr1
  have tq3 := (im_eq_and_re_le_of_ge sq2 tq1).2
  have tq4 := (im_eq_and_re_le_of_ge sq3 tq1).2
  have zq : env "q" + -1 * env "p" = (((env "q").re - (env "p").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [tq1, hr1])
  simp only [Complex.one_re, Complex.add_re] at tq3 tq4
  have hD1 : 0 ≤ min 1 (1 - (env "p").re) := le_min zero_le_one (by linarith)
  have hD2 : min 1 (1 - (env "p").re) ≤ 1 := min_le_left _ _
  have hw := sector_width_lt hy hD1 hD2
  refine powerMovesOut_complex_of_isInSector (D := min 1 (1 - (env "p").re)) (Complex.ext rfl hr1) hy hr2 hD1 hD2 (by linarith [min_le_right 1 (1 - (env "p").re)]) ?_ hv
  exact ((isInSector_const _ ka).add hw (isInSector_term u0 kb zq (by linarith) (le_min (by linarith) (by linarith))))

/-- With `p = 4` and `n = 1/2`, `(y^4)^(1/2)` is the integrand. -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample : String → ℂ := fun s => if s = "a" ∨ s = "d" then 1 else if s = "p" then 4 else if s = "q" then 2 else if s = "n" then 2⁻¹ else 0

/-- Over ℂ, at `a = d = 1`, `p = 4`, `q = 2`, `n = 1/2`, the others `0`, with `F(y) = y` and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange_not_holds_complex : ¬rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fn n l = (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ)) rfl rfl rfl rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (t := 1 + 2 * Complex.I) ?_ ?_ ?_
  · have k1 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))) rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 2 (by norm_num [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    have k2 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))) rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 1 (by norm_num [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    simp only [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, List.forall_mem_cons]
    exact ⟨.inr (.inr (.inr (k1))), .inr (.inr (.inr (k2))), by simp⟩
  · filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
    simp [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', h.1, h.2]
    have i4 : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    have i2 : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    refine ⟨?_, ?_⟩ <;> tauto
  · refine not_reductionAt_of_value_ne (by decide) ?_
    have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
    simp [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, e]
    exact fourth_power_root_ne

/-- With `p = 1` and `n = 1/2`, the root of `y` is the integrand. -/
def rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "a" ∨ s = "d" ∨ s = "p" then 1 else if s = "n" then 2⁻¹ else 0

/-- Over ℂ, at `a = d = p = 1`, `n = 1/2`, the others `0`, with `F(y) = y` and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_not_holds_complex : ¬rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fn n l = (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  have ha : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  have ha' : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).fnDefined .abs z := fun _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ)) rfl rfl rfl rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample (t := Complex.I) ?_ ?_ ?_
  · simp [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', hv]
  · refine not_reductionAt_of_value_ne (by decide) ?_
    simp [rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule074FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, ha]
    exact one_ne_root_I

/-- The rule under any conditions for which the power of `y` moves out of the power of the sum. -/
theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hM : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ y : 𝕜, P.powDefined y (env "p") → P.powDefined y (env "q") → P.powDefined y (env "r") →
      PowerMovesOut P y (env "p") (env "a" + env "b" * P.pow y (env "q" + -1 * env "p") + env "c" * P.pow y (env "r" + -1 * env "p")) (env "n")) :
    ReductionHoldsForAllExponents I P "x" cs rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.body rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.result rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hM := hM env hc
  simp only [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") := by tauto
  have h1 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") := by tauto
  have h2 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "r") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h0 h2
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r")) (env "n") := by tauto
  have hs : env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r") = P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") * (env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r" + -1 * env "p")) := by rw [e1, e2]; ring
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM _ h0 h1 h2 hv
  rw [mul_comm (env "p") (env "n")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "u" [x]) * f3

/-- Over ℝ for every exponent `n`, if the power of `F(d + e x)` that is taken out does not change its sign: one of the exponents is not an integer, or `p` and `n p` are even. -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange : CalculusRule := { rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "p")) (.or (.nint (.var "q")) (.or (.nint (.var "r")) (.or (.int (.var "n")) (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))))))),
    .or (.nint (.var "p")) (.or (.nint (.var "q")) (.or (.nint (.var "r")) (.or (.int (.var "n")) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))))))]
  description := "Rubi 4.17.3.0 4.7.5 #75 for every exponent n for which the powers of F(d + e x) keep their sign" }

/-- The heads `rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange` uses, with their registered meanings. -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads : List HeadSemantics := []

theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange_holds_real : rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves L ?_
  intro env hc y h0 h1 h2 hv
  simp only [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and, and_true, Int.cast_ofNat, zpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hy : (∃ k : ℤ, env "n" = k) ∨ 0 < y ∨ (∃ j : ℤ, env "p" = 2 * j) ∧ ∃ j : ℤ, env "p" * env "n" = 2 * j := by
    rcases hc1 with h | h | h | h | ⟨-, j, hj⟩
    · exact .inr (.inl (pos_of_noninteger_power h0 h))
    · exact .inr (.inl (pos_of_noninteger_power h1 h))
    · exact .inr (.inl (pos_of_noninteger_power h2 h))
    · exact .inl h
    · rcases hc2 with h | h | h | h | ⟨-, k, hk⟩
      · exact .inr (.inl (pos_of_noninteger_power h0 h))
      · exact .inr (.inl (pos_of_noninteger_power h1 h))
      · exact .inr (.inl (pos_of_noninteger_power h2 h))
      · exact .inl h
      · exact .inr (.inr ⟨⟨j, by linear_combination 2 * hj⟩, k, by linear_combination 2 * hk⟩)
  exact powerMovesOut_real_values h0 hy hv

/-- For an exponent `n` that is not an integer, over ℝ: the powers of the absolute values, also where the base is negative. -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases : CalculusRule := { rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "n")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p")))))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.var "p"))))))) (.var "n"))))]
  description := "Rubi 4.17.3.0 4.7.5 #75 for an exponent n that is not an integer, with absolute values" }

/-- The heads `rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases` uses, with their registered meanings. -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ env : String → 𝕜, (¬∃ k : ℤ, env "n" = k) → ∀ y w : 𝕜, P.powDefined y (env "p") → P.powDefined (P.pow y (env "p") * w) (env "n") →
      P.powDefined (I.fn .abs y) (env "n" * env "p") ∧ P.powDefined (I.fn .abs w) (env "n") ∧
        P.pow (P.pow y (env "p") * w) (env "n") = P.pow (I.fn .abs y) (env "n" * env "p") * P.pow (I.fn .abs w) (env "n")) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.conditions rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.body rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.result rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have h0 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") := by tauto
  have h1 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") := by tauto
  have h2 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "r") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d2, e2⟩ := L.pow_eq_pow_mul_pow_sub h0 h2
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r")) (env "n") := by tauto
  have hs : env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r") = P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") * (env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r" + -1 * env "p")) := by rw [e1, e2]; ring
  rw [hs] at hv ⊢
  obtain ⟨g1, g2, g3⟩ := hM env hc _ _ h0 hv
  have g4 := ha (I.ext.fn "F" [env "d" + env "e" * x])
  have g5 := ha (env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "r" + -1 * env "p"))
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "u" [x]) * g3

theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_real : rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads],
    fun E _ => rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_of_absolute_values (InterpretationLaws.realWithHeads E) (fun _ => trivial) fun env hc y w h1 h2 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := real_pow_mul_eq_abs (p := env "n") h1 (pos_of_noninteger_power h2 hc)
  rw [mul_comm (env "p") (env "n")] at f3
  exact ⟨.inl f1, .inl f2, f3⟩

/-- For every exponent `n`, over ℝ and ℂ without a cut, for coefficients that are not negative and exponents of `F(d + e x)` between -1 and 1, one of them not an integer. -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients : CalculusRule := { rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "NonnegativeCoefficients"
  conditions := [.or (.nint (.var "p")) (.or (.nint (.var "q")) (.nint (.var "r"))),
    .ge (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "c") (.int 0),
    .ge (.var "p") (.int (-1)),
    .ge (.var "q") (.var "p"),
    .ge (.int 1) (.var "q"),
    .ge (.app2 .add (.var "p") (.int 1)) (.var "q"),
    .ge (.var "r") (.var "p"),
    .ge (.int 1) (.var "r"),
    .ge (.app2 .add (.var "p") (.int 1)) (.var "r")]
  description := "Rubi 4.17.3.0 4.7.5 #75 for every exponent n, for coefficients that are not negative and exponents of F(d + e x) between -1 and 1 that are not all integers" }

/-- The heads `rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients` uses, with their registered meanings. -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads : List HeadSemantics := []

theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients_holds_real : rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.HoldsForAllExponentsWithHeads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads], fun E _ => rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves (InterpretationLaws.realWithHeads E) ?_⟩
  intro env hc y h0 h1 h2 hv
  simp only [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and] at hc
  have hy : 0 < y := by
    rcases hc.1 with h | h | h
    · exact pos_of_noninteger_power h0 h
    · exact pos_of_noninteger_power h1 h
    · exact pos_of_noninteger_power h2 h
  exact powerMovesOut_real_values h0 (.inr (.inl hy)) hv

theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients_holds_complex : rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.HoldsForAllExponentsWithHeads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads], fun E _ => rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves (InterpretationLaws.complexWithHeads E) ?_⟩
  intro env hc y h0 h1 h2 hv
  simp [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] at hc
  obtain ⟨hn, ka, kb, kc, hr, sq1, sq2, sq3, sr1, sr2, sr3⟩ := hc
  have hy : y ∈ Complex.slitPlane := by
    by_contra h
    have h' : ∀ {e : ℂ}, (PowerExtension.complexWithHeads E).powDefined y e → ∃ k : ℤ, e = k := fun h1 => (h1.resolve_left h).2
    rcases hn with h | h | h
    · obtain ⟨k, hk⟩ := h' h0; exact h k hk
    · obtain ⟨k, hk⟩ := h' h1; exact h k hk
    · obtain ⟨k, hk⟩ := h' h2; exact h k hk
  replace ka : 0 ≤ (env "a").re ∧ (env "a").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge ka rfl
  replace kb : 0 ≤ (env "b").re ∧ (env "b").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kb rfl
  replace kc : 0 ≤ (env "c").re ∧ (env "c").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kc rfl
  obtain ⟨hr1, hr2⟩ := im_eq_and_re_le_of_ge hr (by simp)
  simp only [Complex.neg_re, Complex.one_re] at hr2
  have u0 := Complex.slitPlane_ne_zero hy
  obtain ⟨tq1, tq2⟩ := im_eq_and_re_le_of_ge sq1 hr1
  have tq3 := (im_eq_and_re_le_of_ge sq2 tq1).2
  have tq4 := (im_eq_and_re_le_of_ge sq3 tq1).2
  have zq : env "q" + -1 * env "p" = (((env "q").re - (env "p").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [tq1, hr1])
  simp only [Complex.one_re, Complex.add_re] at tq3 tq4
  obtain ⟨tr1, tr2⟩ := im_eq_and_re_le_of_ge sr1 hr1
  have tr3 := (im_eq_and_re_le_of_ge sr2 tr1).2
  have tr4 := (im_eq_and_re_le_of_ge sr3 tr1).2
  have zr : env "r" + -1 * env "p" = (((env "r").re - (env "p").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [tr1, hr1])
  simp only [Complex.one_re, Complex.add_re] at tr3 tr4
  have hD1 : 0 ≤ min 1 (1 - (env "p").re) := le_min zero_le_one (by linarith)
  have hD2 : min 1 (1 - (env "p").re) ≤ 1 := min_le_left _ _
  have hw := sector_width_lt hy hD1 hD2
  refine powerMovesOut_complex_of_isInSector (D := min 1 (1 - (env "p").re)) (Complex.ext rfl hr1) hy hr2 hD1 hD2 (by linarith [min_le_right 1 (1 - (env "p").re)]) ?_ hv
  exact (((isInSector_const _ ka).add hw (isInSector_term u0 kb zq (by linarith) (le_min (by linarith) (by linarith)))).add hw (isInSector_term u0 kc zr (by linarith) (le_min (by linarith) (by linarith))))

/-- With `p = 4` and `n = 1/2`, `(y^4)^(1/2)` is the integrand. -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample : String → ℂ := fun s => if s = "a" ∨ s = "e" then 1 else if s = "p" then 4 else if s = "q" ∨ s = "r" then 2 else if s = "n" then 2⁻¹ else 0

/-- Over ℂ, at `a = e = 1`, `p = 4`, `q = r = 2`, `n = 1/2`, the others `0`, with `F(y) = y` and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange_not_holds_complex : ¬rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fn n l = (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ)) rfl rfl rfl rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (t := 1 + 2 * Complex.I) ?_ ?_ ?_
  · have k1 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))) rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 2 (by norm_num [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    have k2 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))) rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 1 (by norm_num [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    simp only [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, List.forall_mem_cons]
    exact ⟨.inr (.inr (.inr (.inr (k1)))), .inr (.inr (.inr (.inr (k2)))), by simp⟩
  · filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
    simp [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', h.1, h.2]
    have i4 : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    have i2 : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    refine ⟨?_, ?_⟩ <;> tauto
  · refine not_reductionAt_of_value_ne (by decide) ?_
    have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
    simp [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, e]
    exact fourth_power_root_ne

/-- With `p = 1` and `n = 1/2`, the root of `y` is the integrand. -/
def rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "a" ∨ s = "e" ∨ s = "p" then 1 else if s = "n" then 2⁻¹ else 0

/-- Over ℂ, at `a = e = p = 1`, `n = 1/2`, the others `0`, with `F(y) = y` and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_not_holds_complex : ¬rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fn n l = (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  have ha : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  have ha' : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).fnDefined .abs z := fun _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ)) rfl rfl rfl rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample (t := Complex.I) ?_ ?_ ?_
  · simp [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', hv]
  · refine not_reductionAt_of_value_ne (by decide) ?_
    simp [rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule075FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, ha]
    exact one_ne_root_I

/-- The rule under any conditions for which the power of `y` moves out of the power of the sum. -/
theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hM : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ y : 𝕜, P.powDefined y (env "p") → P.powDefined y (env "q") →
      PowerMovesOut P y (env "p") (env "b" + env "a" * P.pow y (-1 * env "p") + env "c" * P.pow y (env "q" + -1 * env "p")) (env "n")) :
    ReductionHoldsForAllExponents I P "x" cs rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.body rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.result rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hM := hM env hc
  simp only [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hF ⊢
  have h0 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") := by tauto
  have h1 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d9, e9⟩ := L.pow_mul_pow_neg h0
  have hv : P.powDefined (env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q")) (env "n") := by tauto
  have hs : env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") = P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") * (env "b" + env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (-1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p")) := by rw [e1]; linear_combination -env "a" * e9
  rw [hs] at hv ⊢
  obtain ⟨f1, f2, f3⟩ := hM _ h0 h1 hv
  rw [mul_comm (env "p") (env "n")] at f1 f3
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "u" [x]) * f3

/-- Over ℝ for every exponent `n`, if the power of `F(d + e x)` that is taken out does not change its sign: one of the exponents is not an integer, or `p` and `n p` are even. -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange : CalculusRule := { rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "p")) (.or (.nint (.var "q")) (.or (.int (.var "n")) (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))))),
    .or (.nint (.var "p")) (.or (.nint (.var "q")) (.or (.int (.var "n")) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))))))]
  description := "Rubi 4.17.3.0 4.7.5 #76 for every exponent n for which the powers of F(d + e x) keep their sign" }

/-- The heads `rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange` uses, with their registered meanings. -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads : List HeadSemantics := []

theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange_holds_real : rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves L ?_
  intro env hc y h0 h1 hv
  simp only [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and, and_true, Int.cast_ofNat, zpow_neg_one, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hy : (∃ k : ℤ, env "n" = k) ∨ 0 < y ∨ (∃ j : ℤ, env "p" = 2 * j) ∧ ∃ j : ℤ, env "p" * env "n" = 2 * j := by
    rcases hc1 with h | h | h | ⟨-, j, hj⟩
    · exact .inr (.inl (pos_of_noninteger_power h0 h))
    · exact .inr (.inl (pos_of_noninteger_power h1 h))
    · exact .inl h
    · rcases hc2 with h | h | h | ⟨-, k, hk⟩
      · exact .inr (.inl (pos_of_noninteger_power h0 h))
      · exact .inr (.inl (pos_of_noninteger_power h1 h))
      · exact .inl h
      · exact .inr (.inr ⟨⟨j, by linear_combination 2 * hj⟩, k, by linear_combination 2 * hk⟩)
  exact powerMovesOut_real_values h0 hy hv

/-- For an exponent `n` that is not an integer, over ℝ: the powers of the absolute values, also where the base is negative. -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases : CalculusRule := { rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "n")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .mul (.int (-1)) (.var "p"))))) (.app2 .mul (.var "c") (.pow (.fn "F" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "p"))))))) (.var "n"))))]
  description := "Rubi 4.17.3.0 4.7.5 #76 for an exponent n that is not an integer, with absolute values" }

/-- The heads `rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases` uses, with their registered meanings. -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_of_absolute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (ha : ∀ z, I.fnDefined .abs z)
    (hM : ∀ env : String → 𝕜, (¬∃ k : ℤ, env "n" = k) → ∀ y w : 𝕜, P.powDefined y (env "p") → P.powDefined (P.pow y (env "p") * w) (env "n") →
      P.powDefined (I.fn .abs y) (env "n" * env "p") ∧ P.powDefined (I.fn .abs w) (env "n") ∧
        P.pow (P.pow y (env "p") * w) (env "n") = P.pow (I.fn .abs y) (env "n" * env "p") * P.pow (I.fn .abs w) (env "n")) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.conditions rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.body rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.result rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have h0 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") := by tauto
  have h1 : P.powDefined (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub h0 h1
  obtain ⟨d9, e9⟩ := L.pow_mul_pow_neg h0
  have hv : P.powDefined (env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q")) (env "n") := by tauto
  have hs : env "a" + env "b" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q") = P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "p") * (env "b" + env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (-1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p")) := by rw [e1]; linear_combination -env "a" * e9
  rw [hs] at hv ⊢
  obtain ⟨g1, g2, g3⟩ := hM env hc _ _ h0 hv
  have g4 := ha (I.ext.fn "F" [env "d" + env "e" * x])
  have g5 := ha (env "b" + env "a" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (-1 * env "p") + env "c" * P.pow (I.ext.fn "F" [env "d" + env "e" * x]) (env "q" + -1 * env "p"))
  refine ⟨by tauto, ?_⟩
  linear_combination -(I.ext.fn "u" [x]) * g3

theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_real : rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads],
    fun E _ => rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_holds_of_absolute_values (InterpretationLaws.realWithHeads E) (fun _ => trivial) fun env hc y w h1 h2 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := real_pow_mul_eq_abs (p := env "n") h1 (pos_of_noninteger_power h2 hc)
  rw [mul_comm (env "p") (env "n")] at f3
  exact ⟨.inl f1, .inl f2, f3⟩

/-- For every exponent `n`, over ℝ and ℂ without a cut, for coefficients that are not negative and exponents of `F(d + e x)` between -1 and 1, one of them not an integer. -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients : CalculusRule := { rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting with
  id := rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting.id ++ "NonnegativeCoefficients"
  conditions := [.or (.nint (.var "p")) (.nint (.var "q")),
    .ge (.var "b") (.int 0),
    .ge (.var "a") (.int 0),
    .ge (.var "c") (.int 0),
    .ge (.var "p") (.int (-1)),
    .ge (.int 0) (.var "p"),
    .ge (.var "q") (.var "p"),
    .ge (.int 1) (.var "q"),
    .ge (.app2 .add (.var "p") (.int 1)) (.var "q")]
  description := "Rubi 4.17.3.0 4.7.5 #76 for every exponent n, for coefficients that are not negative and exponents of F(d + e x) between -1 and 1 that are not all integers" }

/-- The heads `rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients` uses, with their registered meanings. -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads : List HeadSemantics := []

theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients_holds_real : rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.HoldsForAllExponentsWithHeads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads], fun E _ => rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves (InterpretationLaws.realWithHeads E) ?_⟩
  intro env hc y h0 h1 hv
  simp only [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, true_and] at hc
  have hy : 0 < y := by
    rcases hc.1 with h | h
    · exact pos_of_noninteger_power h0 h
    · exact pos_of_noninteger_power h1 h
  exact powerMovesOut_real_values h0 (.inr (.inl hy)) hv

theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients_holds_complex : rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.HoldsForAllExponentsWithHeads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients.heads], fun E _ => rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting_holds_of_moves (InterpretationLaws.complexWithHeads E) ?_⟩
  intro env hc y h0 h1 hv
  simp [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingNonnegativeCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] at hc
  obtain ⟨hn, kb, ka, kc, hr, hr0, sq1, sq2, sq3⟩ := hc
  have hy : y ∈ Complex.slitPlane := by
    by_contra h
    have h' : ∀ {e : ℂ}, (PowerExtension.complexWithHeads E).powDefined y e → ∃ k : ℤ, e = k := fun h1 => (h1.resolve_left h).2
    rcases hn with h | h
    · obtain ⟨k, hk⟩ := h' h0; exact h k hk
    · obtain ⟨k, hk⟩ := h' h1; exact h k hk
  replace kb : 0 ≤ (env "b").re ∧ (env "b").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kb rfl
  replace ka : 0 ≤ (env "a").re ∧ (env "a").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge ka rfl
  replace kc : 0 ≤ (env "c").re ∧ (env "c").im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge kc rfl
  obtain ⟨hr1, hr2⟩ := im_eq_and_re_le_of_ge hr (by simp)
  simp only [Complex.neg_re, Complex.one_re] at hr2
  have u0 := Complex.slitPlane_ne_zero hy
  obtain ⟨hr3, hr4⟩ := im_eq_and_re_le_of_ge hr0 hr1
  have z9 : -1 * env "p" = ((-(env "p").re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hr1])
  simp only [Complex.zero_re] at hr4
  obtain ⟨tq1, tq2⟩ := im_eq_and_re_le_of_ge sq1 hr1
  have tq3 := (im_eq_and_re_le_of_ge sq2 tq1).2
  have tq4 := (im_eq_and_re_le_of_ge sq3 tq1).2
  have zq : env "q" + -1 * env "p" = (((env "q").re - (env "p").re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [tq1, hr1])
  simp only [Complex.one_re, Complex.add_re] at tq3 tq4
  have hD1 : 0 ≤ min 1 (1 - (env "p").re) := le_min zero_le_one (by linarith)
  have hD2 : min 1 (1 - (env "p").re) ≤ 1 := min_le_left _ _
  have hw := sector_width_lt hy hD1 hD2
  refine powerMovesOut_complex_of_isInSector (D := min 1 (1 - (env "p").re)) (Complex.ext rfl hr1) hy hr2 hD1 hD2 (by linarith [min_le_right 1 (1 - (env "p").re)]) ?_ hv
  exact (((isInSector_const _ kb).add hw (isInSector_term u0 ka z9 (by linarith) (le_min (by linarith) (by linarith)))).add hw (isInSector_term u0 kc zq (by linarith) (le_min (by linarith) (by linarith))))

/-- With `p = 4` and `n = 1/2`, `(y^4)^(1/2)` is the integrand. -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample : String → ℂ := fun s => if s = "b" ∨ s = "e" then 1 else if s = "p" then 4 else if s = "q" then 2 else if s = "n" then 2⁻¹ else 0

/-- Over ℂ, at `b = e = 1`, `p = 4`, `q = 2`, `n = 1/2`, the others `0`, with `F(y) = y` and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange_not_holds_complex : ¬rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.HoldsForAllExponentsWithHeads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fn n l = (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ)) rfl rfl rfl rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (t := 1 + 2 * Complex.I) ?_ ?_ ?_
  · have k1 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))) rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 2 (by norm_num [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    have k2 : ConditionHoldsWithPowers _ (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))) rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) :=
      conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hD]) 1 (by norm_num [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, hP, Complex.cpow_neg_one])
    simp only [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, List.forall_mem_cons]
    exact ⟨.inr (.inr (.inr (k1))), .inr (.inr (.inr (k2))), by simp⟩
  · filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
    simp [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', h.1, h.2]
    have i4 : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    have i2 : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    refine ⟨?_, ?_⟩ <;> tauto
  · refine not_reductionAt_of_value_ne (by decide) ?_
    have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
    simp [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingWithoutSignChange, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, e]
    exact fourth_power_root_ne

/-- With `p = 1` and `n = 1/2`, the root of `y` is the integrand. -/
def rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "b" ∨ s = "e" ∨ s = "p" then 1 else if s = "n" then 2⁻¹ else 0

/-- Over ℂ, at `b = e = p = 1`, `n = 1/2`, the others `0`, with `F(y) = y` and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases_not_holds_complex : ¬rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  have hP : (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
  have hu : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fn n l = (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ) n l.sum := fun _ _ => rfl
  have hu' : ∀ n l, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).ext.fnDefined n l := fun _ _ => trivial
  have ha : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  have ha' : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ))).fnDefined .abs z := fun _ => trivial
  refine not_holdsOffAllCutsWithHeads_nil_complex_of_not_reductionAt (functionsOfArgument (fun n z => if n = "F" then z else 1 : String → ℂ → ℂ)) rfl rfl rfl rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample (t := Complex.I) ?_ ?_ ?_
  · simp [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hD, hP, hu, hu', hv]
  · refine not_reductionAt_of_value_ne (by decide) ?_
    simp [rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBases, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewriting, rubi04_07_05Rule076FunctionTimesPowerOfPowerSumInFunctionOfLinearRewritingAbsoluteBasesSample, evalWithPowers, evalArgumentsWithPowers, hP, hu, ha]
    exact one_ne_root_I

end OSR.Rubi
