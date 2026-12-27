module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
public import OSR.Toolkit.QuadraticBinomialPoleSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Explicit partial fractions for the quadratic branch -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit

/-- Keep the sinh weight and separate the negative powers of the two linear poles. -/
def rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums : CalculusRule :=
  { rubi06_01_11Rule005BinomialPowerTimesSinhRewriting with
    id := "integration.rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums"
    integrals := [("I1", .app2 .mul (.app1 .sinh (.linearFactor "c" "d"))
      quadraticBinomialPoleSums)]
    offCutComplex := []
    description := "Separate the distinct poles of the negative quadratic-binomial power"
    conditions := quadraticBinomialPoleConditions }

noncomputable def rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums_holds_real :
    rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums.heads .real := .of_off_all_cuts_real <|
  holds_for_all_exponents_real_of_quadratic_binomial_poles {}

theorem rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums_holds_complex :
    rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi06_01_11Rule005BinomialPowerTimesSinhRewritingWithQuadraticPoleSums.heads .complex := .of_off_all_cuts (by decide) <|
  holds_for_all_exponents_complex_of_quadratic_binomial_poles {}

/-- Keep the cosh weight and separate the negative powers of the two linear poles. -/
def rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums : CalculusRule :=
  { rubi06_01_11Rule006BinomialPowerTimesCoshRewriting with
    id := "integration.rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums"
    integrals := [("I1", .app2 .mul (.app1 .cosh (.linearFactor "c" "d"))
      quadraticBinomialPoleSums)]
    offCutComplex := []
    description := "Separate the distinct poles of the negative quadratic-binomial power"
    conditions := quadraticBinomialPoleConditions }

noncomputable def rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums_holds_real :
    rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums.heads .real := .of_off_all_cuts_real <|
  holds_for_all_exponents_real_of_quadratic_binomial_poles {}

theorem rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums_holds_complex :
    rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi06_01_11Rule006BinomialPowerTimesCoshRewritingWithQuadraticPoleSums.heads .complex := .of_off_all_cuts (by decide) <|
  holds_for_all_exponents_complex_of_quadratic_binomial_poles {}

/-- Keep the sinh weight and separate the negative powers of the two linear poles. -/
def rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums : CalculusRule :=
  { rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewriting with
    id := "integration.rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.linearFactor "c" "d")))
      quadraticBinomialPoleSums)]
    offCutComplex := []
    description := "Separate the distinct poles of the negative quadratic-binomial power"
    conditions := quadraticBinomialPoleConditions }

noncomputable def rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums_holds_real :
    rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums.heads .real := .of_off_all_cuts_real <|
  holds_for_all_exponents_real_of_quadratic_binomial_poles {}

theorem rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums_holds_complex :
    rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi06_01_11Rule017XPowerTimesBinomialPowerTimesSinhRewritingWithQuadraticPoleSums.heads .complex := .of_off_all_cuts (by decide) <|
  holds_for_all_exponents_complex_of_quadratic_binomial_poles {}

/-- Keep the cosh weight and separate the negative powers of the two linear poles. -/
def rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums : CalculusRule :=
  { rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewriting with
    id := "integration.rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cosh (.linearFactor "c" "d")))
      quadraticBinomialPoleSums)]
    offCutComplex := []
    description := "Separate the distinct poles of the negative quadratic-binomial power"
    conditions := quadraticBinomialPoleConditions }

noncomputable def rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums_holds_real :
    rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums.heads .real := .of_off_all_cuts_real <|
  holds_for_all_exponents_real_of_quadratic_binomial_poles {}

theorem rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums_holds_complex :
    rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums.HoldsForAllExponentsWithHeads rubi06_01_11Rule018XPowerTimesBinomialPowerTimesCoshRewritingWithQuadraticPoleSums.heads .complex := .of_off_all_cuts (by decide) <|
  holds_for_all_exponents_complex_of_quadratic_binomial_poles {}

end OSR.Rubi
