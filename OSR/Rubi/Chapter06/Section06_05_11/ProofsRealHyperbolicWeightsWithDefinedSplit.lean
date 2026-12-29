module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules013To014
import OSR.Toolkit.RealArbitraryScaleSplit

@[expose] public section

/-! # Pulling a monomial scale out past a hyperbolic weight

A nonintegral monomial order and positive scale force a positive coordinate.
A nonintegral phase order also forces it, even when the monomial order is integral.
On that whole source chart the split order may be any defined real value.
The signed integer chart remains valid as before. The written cofactor
and the two integral expressions themselves do not change.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

noncomputable def arbHyperbolicSecantSplitSample : String → ℝ
  | "b" => 0
  | "e" => 2
  | "m" => 1 / 2
  | _ => 1

noncomputable def arbHyperbolicSecantSplitSampleHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 1 / 3, fnDefined := fun _ _ => True }

private theorem arbitrary_scale_split_half_not_integer :
    ¬ ∃ n : ℤ, (1 / 2 : ℝ) = (n : ℝ) := by
  rintro ⟨n, hn⟩
  have h : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  have hi : (2 : ℤ) * n = 1 := by exact_mod_cast h
  omega

/-- At positive scale, only the definedness of the split order is needed when `m` is not integral. -/
def rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit : CalculusRule := { rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting with
  id := "integration.rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit"
  legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:13"
  conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0)),
    .or (.or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))) (.nint (.var "n")),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.gt (.var "e") (.int 0))] }

noncomputable def rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit.heads : List HeadSemantics := []

theorem rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit.heads rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit.heads], fun E _ => ?_⟩
  refine real_arbitrary_scale_split_holds E "e" (by decide) (by decide)
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) (some (.nint (.var "n"))) ?_
  intro env t hn hw
  change True ∧ ¬ ∃ i : ℤ, env "n" = i at hn
  have hpow : (PowerExtension.realWithHeads E).powDefined t (env "n") := by
    have h := hw.1.2.2.1.2.2.2
    simpa only [TermIsDefined, exprValue, Expr.closed, Function.update_self,
      Function.update_of_ne (by decide : "n" ≠ "x"), Bool.false_eq_true, false_and, false_or, true_and] using h
  exact hpow.resolve_right (fun h => hn.2 h.2)

/-- `x=1`, `m=1/2` and `k(m)=1/3` lie on the new chart. -/
theorem rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit_instance :
    let r := rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit
    let E := arbHyperbolicSecantSplitSampleHeads
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P arbHyperbolicSecantSplitSample c) ∧
    DefinedWithPowers I P (Function.update arbHyperbolicSecantSplitSample "x" 1) r.body := by
  norm_num [rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingWithDefinedSplit, rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting, arbHyperbolicSecantSplitSample, arbHyperbolicSecantSplitSampleHeads,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, Real.rpow_one, intValue?_eq_some_iff,
    arbitrary_scale_split_half_not_integer]

/-- At positive scale, only the definedness of the split order is needed when `m` is not integral. -/
def rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit : CalculusRule := { rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting with
  id := "integration.rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit"
  legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:14"
  conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.var "m")) (.gt (.var "e") (.int 0)),
    .or (.or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))) (.nint (.var "n")),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.gt (.var "e") (.int 0))] }

noncomputable def rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit.heads : List HeadSemantics := []

theorem rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit.heads rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit.heads], fun E _ => ?_⟩
  refine real_arbitrary_scale_split_holds E "e" (by decide) (by decide)
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) (some (.nint (.var "n"))) ?_
  intro env t hn hw
  change True ∧ ¬ ∃ i : ℤ, env "n" = i at hn
  have hpow : (PowerExtension.realWithHeads E).powDefined t (env "n") := by
    have h := hw.1.2.2.1.2.2.2
    simpa only [TermIsDefined, exprValue, Expr.closed, Function.update_self,
      Function.update_of_ne (by decide : "n" ≠ "x"), Bool.false_eq_true, false_and, false_or, true_and] using h
  exact hpow.resolve_right (fun h => hn.2 h.2)

/-- `x=1`, `m=1/2` and `k(m)=1/3` lie on the new chart. -/
theorem rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit_instance :
    let r := rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit
    let E := arbHyperbolicSecantSplitSampleHeads
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P arbHyperbolicSecantSplitSample c) ∧
    DefinedWithPowers I P (Function.update arbHyperbolicSecantSplitSample "x" 1) r.body := by
  have hn : Real.sinh 2 ≠ 0 := (Real.sinh_pos_iff.mpr (by norm_num)).ne'
  norm_num [rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingWithDefinedSplit, rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting, arbHyperbolicSecantSplitSample, arbHyperbolicSecantSplitSampleHeads,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, Real.rpow_one, hn, intValue?_eq_some_iff,
    arbitrary_scale_split_half_not_integer]

end OSR.Rubi
