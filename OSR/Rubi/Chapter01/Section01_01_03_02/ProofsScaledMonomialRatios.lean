module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Removing the integer part from a locally constant monomial quotient

The logarithmic derivatives of the two powers in `(c x)^m / x^m` agree. The
quotient therefore needs only a defined denominator, not an integer-part head
or a condition on a binomial exponent that happens to imply definedness.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem scaled_monomial_ratio_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F H : Expr}
    (check : monomialCheck [.ne (.var "c") (.int 0), .or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))]
      F H "c" "m" [] = true)
    (occurs : (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m") : Expr).occurs F = true)
    (nOccurs : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (N : InterpretationLawsNearPoint I P) (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] F
      (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
        (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1")) [("I1", H)] := by
  have scaled (env : String → 𝕜) (x : 𝕜)
      (h : TermIsDefined I P (Function.update env "x" x) F) : P.powDefined (env "c" * x) (env "m") := by
    have h := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) h
      (by simpa [Expr.isArgList] using occurs)
    simpa [TermIsDefined, exprValue, Expr.closed] using h
  have strong := L.reductionHolds_mul_const_pow_div_pow "c" "m" [] check (fun env hc x hx => by
    have hm := hc.2.1
    simp only [ConditionHolds, TermIsDefined, exprValue, Int.cast_zero, true_and] at hm
    rcases hm with h | h | h
    · exact (N.scale _ _ _ (.inl h) (scaled env x hx)).2.1
    · exact (N.scale _ _ _ (.inr h) (scaled env x hx)).2.1
    · exact A _ (L.powDefined_x_of_pow_occurs (by decide) hx nOccurs) h)
  intro env hc x hx
  have he : env "c" ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _
    (scaled env x ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.mp hx.self_of_nhds)))).1
  exact strong env (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using he
    · exact hc _ hq) x hx

def rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:10"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .real :=
  scaled_monomial_ratio_holds InterpretationLaws.real (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.real (NonintegerPowerImpliesAllPowers.realWithHeads _)

theorem rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_off_all_cuts : rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsOffAllCuts .complex :=
  scaled_monomial_ratio_holds InterpretationLaws.complex (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.complex (NonintegerPowerImpliesAllPowers.complexWithHeads _)

theorem rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:11"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .real :=
  scaled_monomial_ratio_holds InterpretationLaws.real (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.real (NonintegerPowerImpliesAllPowers.realWithHeads _)

theorem rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_off_all_cuts : rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsOffAllCuts .complex :=
  scaled_monomial_ratio_holds InterpretationLaws.complex (by decide) (by decide) (by decide)
    InterpretationLawsNearPoint.complex (NonintegerPowerImpliesAllPowers.complexWithHeads _)

theorem rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:62"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:63"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:66"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio_holds_off_all_cuts

def rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewritingMonomialRatio : CalculusRule := { rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewritingMonomialRatio"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:67"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  conditions := [.or (.int (.var "m")) (.or (.gt (.var "c") (.int 0)) (.nint (.var "n")))] }

theorem rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real : rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_real

theorem rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_complex : rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewritingMonomialRatio.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio_holds_off_all_cuts

end OSR.Rubi
