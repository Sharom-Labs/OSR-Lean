module

public import OSR.Rubi.Chapter01.Section01_02_01_07.ProofsRules001To017OfPolynomialAndQuadraticPowerByRewriting
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealArbitraryScaleSplit

@[expose] public section

/-! # Real weighted quadratic factorizations on the source power chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Split the real product power when the written source forces a positive first factor or `p` is integral. -/
def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit : CalculusRule := { rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (d+e x)^m (a+b x+c x^2)^p:11"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.nint (.var "m")),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit.heads : List HeadSemantics := []

theorem rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit.heads rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "m" = m,
      env "b" = b at *
  obtain ⟨hbal, horder, he, hd⟩ := hc
  obtain ⟨⟨hL, hW⟩, hQ⟩ := hF
  let B := d + e * x
  let C := a * d⁻¹ + c * e⁻¹ * x
  have H : a + b * x + c * x ^ 2 = B * C := by
    dsimp [B, C]
    field_simp
    linear_combination -x * hbal
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hL hQ ⊢
  rw [H] at hQ ⊢
  have hw : (∃ j : ℤ, p = j) ∨ 0 < B := horder.imp id (fun hn => hL.resolve_right (fun hy => hn hy.2))
  obtain ⟨hB, hC, hBC⟩ := (real_pow_split_iff (u := B) (v := C) hL hQ).2 hw
  rw [add_comm m p]
  refine ⟨⟨⟨hB, ⟨hd, he⟩, hC⟩, hW⟩, ?_⟩
  change B ^ (p + m) * C ^ p * _ = B ^ m * _ * (B * C) ^ p
  rw [hBC]; ring

private theorem half_not_integer : ¬ ∃ j : ℤ, (1/2 : ℝ) = j := by
  rintro ⟨j, hj⟩
  have h : ((2*j : ℤ) : ℝ) = 1 := by push_cast; linarith
  exact (by omega : 2*j ≠ 1) (by exact_mod_cast h)

private def weightedSplitInstance : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private noncomputable def splitEnv (a b c : ℝ) (name : String) : ℝ :=
  if name = "p" ∨ name = "q" ∨ name = "m" then 1/2
  else if name = "a" then a else if name = "b" then b else if name = "c" then c
  else if name = "n2" ∨ name = "x" then 2 else 1

/-- The source and residual are defined with `p = 1/2`, outside the old integral-order chart. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation weightedSplitInstance
    let P := PowerExtension.realWithHeads weightedSplitInstance
    let env := splitEnv 1 3 2
    let r := rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit
    AllConditionsHold I P env r.conditions ∧ TermIsDefined I P env r.body ∧
      AllIntegrandsDefined I P env r.integrals := by
  norm_num [rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerateWithPowerDomainSplit, rubi01_02_01_07Rule017LinearPowerTimesPolynomialTimesQuadraticPowerRewritingNondegenerate, splitEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, Real.rpow_one,
    Real.rpow_neg_one, intValue?_eq_some_iff, half_not_integer, weightedSplitInstance, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

end OSR.Rubi
