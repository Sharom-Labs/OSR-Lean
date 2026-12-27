module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LocallyConstantFactor
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section
noncomputable section

/-! # Complex monomial quotients off the cut of the new base -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology


local notation "xE" => Expr.var "x"
local notation "mE" => Expr.var "m"
local notation "cxE" => Expr.app2 OSR.BinaryOperation.mul (Expr.var "c") xE
local notation "F₀" => Expr.pow cxE mE
local notation "H₀" => Expr.pow xE mE
local notation "binomial(" a "," b "," q ")" => Expr.pow
  (Expr.app2 OSR.BinaryOperation.add (Expr.var a)
    (Expr.app2 OSR.BinaryOperation.mul (Expr.var b) (Expr.pow xE (Expr.var "n")))) q

/-- The cut of `x` itself ensures that the quotient denominator has a value. The
source power gives `c ≠ 0`, so neither an integer part nor a parameter guard is needed. -/
private theorem scaled_ratio_off_cut (E : HeadInterpretation ℂ) {F H : Expr} {B : List Expr}
    (hF : (factorsOfProduct F).Perm (F₀ :: B)) (hH : (factorsOfProduct H).Perm (H₀ :: B)) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" [] (undefinedOnBranchCutsOf F [xE])
      (.app2 .mul (.app2 .mul F₀ (.pow H₀ (.int (-1)))) (.var "I1")) [("I1", H)] := by
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env _ t ht => ?_
  have h := (definedWithPowers_undefinedOnBranchCutsOf_complex F [xE]).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht.self_of_nhds)
  have hterms := (termIsDefined_factors _ _).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h.1)
  have dF : (PowerExtension.complexWithHeads E).powDefined (env "c" * t) (env "m") := by
    simpa [TermIsDefined, exprValue, Expr.closed] using hterms _ (hF.mem_iff.2 (List.mem_cons_self ..))
  have dH : (PowerExtension.complexWithHeads E).powDefined t (env "m") :=
    .inl (by simpa [evalWithPowers] using (h.2 xE (List.mem_singleton_self _)).2)
  have hc := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ dF)).1
  obtain ⟨_, _, -, dC, eqC⟩ := L.hasDerivAt_scaled_monomial_ratio_eq_zero (k := 0) hc 0 (by simp) dF dH
  have e0 : (PowerExtension.complexWithHeads E).pow (env "c") 0 = 1 := by
    simpa using L.pow.pow_int (env "c") 0
  simp only [Int.cast_zero, mul_zero, add_zero, e0, one_mul] at dC eqC
  refine ⟨⟨(termIsDefined_factors _ _).2 fun a ha => ?_, trivial⟩, ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp (hH.mem_iff.mp ha) with rfl | hb
    · simpa [TermIsDefined, exprValue, Expr.closed] using dH
    · exact hterms _ (hF.mem_iff.mpr (List.mem_cons_of_mem _ hb))
  · have d0 := L.alg.ne_zero _ _ dH
    simp [TermIsDefined, exprValue, Expr.closed, dF, dH, d0]
  · simpa [exprValue, Expr.closed] using dC
  · conv_rhs => rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
      evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    rw [exprValue_eq_prod_factorsOfProduct _ H,
      exprValue_eq_prod_factorsOfProduct _ F, (hH.map _).prod_eq, (hF.map _).prod_eq]
    simp only [List.map_cons, List.prod_cons, exprValue, Expr.closed, Function.update_self, Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "m" ≠ "x"), zpow_neg_one]
    rw [← mul_assoc, eqC]

def rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:70"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := [(.var "x")]
  conditions := [] }

def rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts_holds_complex : rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule089XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  exact scaled_ratio_off_cut E (B := [binomial("a", "b", (.var "p"))]) (by decide) (by decide)

def rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:71"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := [(.var "x")]
  conditions := [] }

def rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts_holds_complex : rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule090XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  exact scaled_ratio_off_cut E (B := [binomial("a1", "b1", (.var "p")),
    binomial("a2", "b2", (.var "p"))]) (by decide) (by decide)

def rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:98"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := [(.var "x")]
  conditions := [] }

def rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts_holds_complex : rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule098XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  exact scaled_ratio_off_cut E (B := [binomial("a", "b", (.var "p"))]) (by decide) (by decide)

def rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:99"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := [(.var "x")]
  conditions := [] }

def rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts_holds_complex : rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule099XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  exact scaled_ratio_off_cut E (B := [binomial("a1", "b1", (.var "p")),
    binomial("a2", "b2", (.var "p"))]) (by decide) (by decide)

def rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Rule102XPowerOverBinomialRewriting with
  id := "integration.rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:79"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := [(.var "x")]
  conditions := [] }

def rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts_holds_complex : rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule102XPowerOverBinomialRewritingMonomialRatioAwayFromBranchCuts.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  exact scaled_ratio_off_cut E (B := [binomial("a", "b", (.int (-1)))]) (by decide) (by decide)

def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:74"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := [(.var "x")]
  conditions := [] }

def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts_holds_complex : rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingMonomialRatioAwayFromBranchCuts.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  exact scaled_ratio_off_cut E (B := [binomial("a", "b", (.var "p"))]) (by decide) (by decide)

def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:75"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  offCutComplex := [(.var "x")]
  conditions := [] }

def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts_holds_complex : rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingMonomialRatioAwayFromBranchCuts.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  exact scaled_ratio_off_cut E (B := [binomial("a1", "b1", (.var "p")),
    binomial("a2", "b2", (.var "p"))]) (by decide) (by decide)

end OSR.Rubi
