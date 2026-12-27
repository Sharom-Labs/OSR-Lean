module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.RealBinomialFunctionFractions

@[expose] public section
noncomputable section

/-! # Real partial fractions of a binomial in an arbitrary function -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

/-- Rationalize the conjugate roots to reduce the binomial to real fractions. -/
def rubi09_03Rule060OneOverBinomialInFunctionRewritingRealPartialFractions : CalculusRule :=
  { RealBinomialFunctionFractions.chart rubi09_03Rule060OneOverBinomialInFunctionRewriting true with
    id := "integration.rubi09_03Rule060OneOverBinomialInFunctionRewritingRealPartialFractions" }

def rubi09_03Rule060OneOverBinomialInFunctionRewritingRealPartialFractions.heads : List HeadSemantics := [finiteSum]

theorem rubi09_03Rule060OneOverBinomialInFunctionRewritingRealPartialFractions_holds_real :
    rubi09_03Rule060OneOverBinomialInFunctionRewritingRealPartialFractions.HoldsForAllExponentsWithHeads rubi09_03Rule060OneOverBinomialInFunctionRewritingRealPartialFractions.heads .real := by
  refine ⟨by simp [rubi09_03Rule060OneOverBinomialInFunctionRewritingRealPartialFractions.heads, AllHeadsHaveMeaning, finiteSum], ?_⟩
  intro E hE
  exact RealBinomialFunctionFractions.holds E rubi09_03Rule060OneOverBinomialInFunctionRewriting true
    (hE finiteSum (by simp [rubi09_03Rule060OneOverBinomialInFunctionRewritingRealPartialFractions.heads]) _ rfl) rfl rfl

/-- Rationalize the conjugate roots to reduce the binomial to real fractions. -/
def rubi09_03Rule061OneOverBinomialInFunctionRewritingRealPartialFractions : CalculusRule :=
  { RealBinomialFunctionFractions.chart rubi09_03Rule061OneOverBinomialInFunctionRewriting false with
    id := "integration.rubi09_03Rule061OneOverBinomialInFunctionRewritingRealPartialFractions" }

def rubi09_03Rule061OneOverBinomialInFunctionRewritingRealPartialFractions.heads : List HeadSemantics := [finiteSum]

theorem rubi09_03Rule061OneOverBinomialInFunctionRewritingRealPartialFractions_holds_real :
    rubi09_03Rule061OneOverBinomialInFunctionRewritingRealPartialFractions.HoldsForAllExponentsWithHeads rubi09_03Rule061OneOverBinomialInFunctionRewritingRealPartialFractions.heads .real := by
  refine ⟨by simp [rubi09_03Rule061OneOverBinomialInFunctionRewritingRealPartialFractions.heads, AllHeadsHaveMeaning, finiteSum], ?_⟩
  intro E hE
  exact RealBinomialFunctionFractions.holds E rubi09_03Rule061OneOverBinomialInFunctionRewriting false
    (hE finiteSum (by simp [rubi09_03Rule061OneOverBinomialInFunctionRewritingRealPartialFractions.heads]) _ rfl) rfl rfl

end OSR.Rubi
