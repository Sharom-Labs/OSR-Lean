module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
public import OSR.Toolkit.QuadraticBinomialPoleSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Explicit partial fractions for the quadratic branch -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit

/-- Keep the sin weight and separate the negative powers of the two linear poles. -/
def rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums : CalculusRule :=
  { rubi04_01_11Rule005BinomialPowerTimesSinRewriting with
    id := "integration.rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums"
    integrals := [("I1", .app2 .mul (.app1 .sin (.linearFactor "c" "d"))
      quadraticBinomialPoleSums)]
    offCutComplex := []
    description := "Separate the distinct poles of the negative quadratic-binomial power"
    conditions := quadraticBinomialPoleConditions }

noncomputable def rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums_holds_real :
    rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums.heads .real := .of_off_all_cuts_real <|
  holds_for_all_exponents_real_of_quadratic_binomial_poles {}

theorem rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums_holds_complex :
    rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi04_01_11Rule005BinomialPowerTimesSinRewritingWithQuadraticPoleSums.heads .complex := .of_off_all_cuts (by decide) <|
  holds_for_all_exponents_complex_of_quadratic_binomial_poles {}

/-- Keep the cos weight and separate the negative powers of the two linear poles. -/
def rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums : CalculusRule :=
  { rubi04_01_11Rule006BinomialPowerTimesCosRewriting with
    id := "integration.rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums"
    integrals := [("I1", .app2 .mul (.app1 .cos (.linearFactor "c" "d"))
      quadraticBinomialPoleSums)]
    offCutComplex := []
    description := "Separate the distinct poles of the negative quadratic-binomial power"
    conditions := quadraticBinomialPoleConditions }

noncomputable def rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums_holds_real :
    rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums.heads .real := .of_off_all_cuts_real <|
  holds_for_all_exponents_real_of_quadratic_binomial_poles {}

theorem rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums_holds_complex :
    rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi04_01_11Rule006BinomialPowerTimesCosRewritingWithQuadraticPoleSums.heads .complex := .of_off_all_cuts (by decide) <|
  holds_for_all_exponents_complex_of_quadratic_binomial_poles {}

/-- Keep the sin weight and separate the negative powers of the two linear poles. -/
def rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums : CalculusRule :=
  { rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting with
    id := "integration.rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.linearFactor "c" "d")))
      quadraticBinomialPoleSums)]
    offCutComplex := []
    description := "Separate the distinct poles of the negative quadratic-binomial power"
    conditions := quadraticBinomialPoleConditions }

noncomputable def rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums_holds_real :
    rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums.heads .real := .of_off_all_cuts_real <|
  holds_for_all_exponents_real_of_quadratic_binomial_poles {}

theorem rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums_holds_complex :
    rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewritingWithQuadraticPoleSums.heads .complex := .of_off_all_cuts (by decide) <|
  holds_for_all_exponents_complex_of_quadratic_binomial_poles {}

/-- Keep the cos weight and separate the negative powers of the two linear poles. -/
def rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums : CalculusRule :=
  { rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting with
    id := "integration.rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.linearFactor "c" "d")))
      quadraticBinomialPoleSums)]
    offCutComplex := []
    description := "Separate the distinct poles of the negative quadratic-binomial power"
    conditions := quadraticBinomialPoleConditions }

noncomputable def rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums_holds_real :
    rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums.heads .real := .of_off_all_cuts_real <|
  holds_for_all_exponents_real_of_quadratic_binomial_poles {}

theorem rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums_holds_complex :
    rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewritingWithQuadraticPoleSums.heads .complex := .of_off_all_cuts (by decide) <|
  holds_for_all_exponents_complex_of_quadratic_binomial_poles {}

end OSR.Rubi
