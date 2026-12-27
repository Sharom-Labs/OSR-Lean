module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LocallyConstantFactor

@[expose] public section
noncomputable section

/-! # The local quotient between a scaled monomial and the unscaled one -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem weighted_monomial_ratio_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F H : Expr}
    (check : monomialCheck [.ne (.var "g") (.int 0), .or (.int (.var "m")) (.or (.gt (.var "g") (.int 0)) (.nint (.var "n")))]
      F H "g" "m" [] = true)
    (occurs : (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m") : Expr).occurs F = true)
    (nOccurs : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (N : InterpretationLawsNearPoint I P) (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" [.or (.int (.var "m")) (.or (.gt (.var "g") (.int 0)) (.nint (.var "n")))] F
      (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m"))
        (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1")) [("I1", H)] := by
  have scaled (env : String → 𝕜) (x : 𝕜)
      (h : TermIsDefined I P (Function.update env "x" x) F) : P.powDefined (env "g" * x) (env "m") := by
    have h := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) h
      (by simpa [Expr.isArgList] using occurs)
    simpa [TermIsDefined, exprValue, Expr.closed] using h
  have strong := L.reductionHolds_mul_const_pow_div_pow "g" "m" [] check (fun env hc x hx => by
    have hm := hc.2.1
    simp only [ConditionHolds, TermIsDefined, exprValue, Int.cast_zero, true_and] at hm
    rcases hm with h | h | h
    · exact (N.scale _ _ _ (.inl h) (scaled env x hx)).2.1
    · exact (N.scale _ _ _ (.inr h) (scaled env x hx)).2.1
    · exact A _ (L.powDefined_x_of_pow_occurs (by decide) hx nOccurs) h)
  intro env hc x hx
  have he : env "g" ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _
    (scaled env x ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.mp hx.self_of_nhds)))).1
  exact strong env (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using he
    · exact hc _ hq) x hx

def rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewritingMonomialRatio : CalculusRule := { rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting with
  id := "integration.rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8"
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1")
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "g") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewritingMonomialRatio_holds_real : rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .real :=
  weighted_monomial_ratio_holds InterpretationLaws.real (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.real (NonintegerPowerImpliesAllPowers.realWithHeads _)

theorem rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewritingMonomialRatio_holds_complex : rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  weighted_monomial_ratio_holds InterpretationLaws.complex (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.complex (NonintegerPowerImpliesAllPowers.complexWithHeads _)

def rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewritingMonomialRatio : CalculusRule := { rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting with
  id := "integration.rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:21"
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1")
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "g") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewritingMonomialRatio_holds_real : rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .real :=
  weighted_monomial_ratio_holds InterpretationLaws.real (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.real (NonintegerPowerImpliesAllPowers.realWithHeads _)

theorem rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewritingMonomialRatio_holds_complex : rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  weighted_monomial_ratio_holds InterpretationLaws.complex (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.complex (NonintegerPowerImpliesAllPowers.complexWithHeads _)

end OSR.Rubi
