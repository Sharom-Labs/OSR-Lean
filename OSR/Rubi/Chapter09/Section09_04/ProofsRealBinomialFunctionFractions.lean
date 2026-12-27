module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_04.StatedVersion4_16Rules019To020
public import OSR.Toolkit.RealBinomialFunctionFractions

@[expose] public section
noncomputable section

/-! # Real partial fractions of a binomial in an arbitrary function -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

/-- Rationalize the conjugate roots to reduce the binomial to real fractions. -/
def rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewritingRealPartialFractions : CalculusRule :=
  { RealBinomialFunctionFractions.chart rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting true with
    id := "integration.rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewritingRealPartialFractions" }

def rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewritingRealPartialFractions.heads : List HeadSemantics := [finiteSum]

theorem rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewritingRealPartialFractions_holds_real :
    rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewritingRealPartialFractions.HoldsForAllExponentsWithHeads rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewritingRealPartialFractions.heads .real := by
  refine ⟨by simp [rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewritingRealPartialFractions.heads, AllHeadsHaveMeaning, finiteSum], ?_⟩
  intro E hE
  exact RealBinomialFunctionFractions.holds E rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting true
    (hE finiteSum (by simp [rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewritingRealPartialFractions.heads]) _ rfl) rfl rfl

/-- Rationalize the conjugate roots to reduce the binomial to real fractions. -/
def rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewritingRealPartialFractions : CalculusRule :=
  { RealBinomialFunctionFractions.chart rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting false with
    id := "integration.rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewritingRealPartialFractions" }

def rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewritingRealPartialFractions.heads : List HeadSemantics := [finiteSum]

theorem rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewritingRealPartialFractions_holds_real :
    rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewritingRealPartialFractions.HoldsForAllExponentsWithHeads rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewritingRealPartialFractions.heads .real := by
  refine ⟨by simp [rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewritingRealPartialFractions.heads, AllHeadsHaveMeaning, finiteSum], ?_⟩
  intro E hE
  exact RealBinomialFunctionFractions.holds E rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting false
    (hE finiteSum (by simp [rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewritingRealPartialFractions.heads]) _ rfl) rfl rfl

end OSR.Rubi
