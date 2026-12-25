module

public import Mathlib.Data.Int.Notation
public import OSR.Core.Rule
import OSR.IntegrationFindings
import OSR.Toolkit.RubiProvenance
import OSR.SymDeriv
public import OSR.Toolkit.ExpressionAbbreviations

@[expose] public section
noncomputable section

/-! Expression abbreviations and source records used in rule statements. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open Filter Topology
open OSR OSR.Calculus






abbrev squareRootExpression (a : Expr) : Expr := .app2 .root a (.int 2)

end

section
open OSR OSR.Calculus Filter Topology







abbrev squareExpression (a : Expr) : Expr := powerExpression a (.int 2)


abbrev sqrtOfAPlusBTimesXSquared : Expr := squareRootExpression (sumExpression (variableExpression "a") (productExpression (variableExpression "b") (squareExpression variableX)))

abbrev cxOverSqrtOfAPlusBTimesXSquared : Expr := productExpression (productExpression (variableExpression "c") variableX) (reciprocalExpression sqrtOfAPlusBTimesXSquared)

abbrev arctanhOfCxOverSqrtOfAPlusBTimesXSquared : Expr := .app1 .arctanh cxOverSqrtOfAPlusBTimesXSquared











abbrev arctanOfCxOverSqrtOfAPlusBTimesXSquared : Expr := .app1 .arctan cxOverSqrtOfAPlusBTimesXSquared






abbrev powerOfExponentialOfLinearInX : Expr := powerExpression (powerExpression (variableExpression "F") (productExpression (variableExpression "c")
  (sumExpression (variableExpression "a") (productExpression (variableExpression "b") (variableExpression "x"))))) (variableExpression "n")





abbrev cosineExpression (e : Expr) : Expr := .app1 .cos e





abbrev negativeExpression (e : Expr) : Expr := productExpression (.int (-1)) e




/-- `log(d x^n)`. -/
abbrev logarithmOfDTimesXPowerN : Expr := logarithmExpression (productExpression (variableExpression "d") (.pow variableX (variableExpression "n")))

/-- `variableA x log(b x)`. -/
abbrev axTimesLogarithmOfBx : Expr := productExpression (productExpression (variableExpression "a") variableX) (logarithmExpression (productExpression (variableExpression "b") variableX))

/-- `b c - a d`. -/
abbrev productBCMinusProductAD : Expr := sumExpression (productExpression (variableExpression "b") (variableExpression "c")) (productExpression (productExpression (.int (-1)) (variableExpression "a")) (variableExpression "d"))

/-- `variableA + b x^n`, `c + d x^n`. -/
abbrev binomialAPlusBTimesXPowerN : Expr := sumExpression (variableExpression "a") (productExpression (variableExpression "b") (.pow variableX (variableExpression "n")))

abbrev binomialCPlusDTimesXPowerN : Expr := sumExpression (variableExpression "c") (productExpression (variableExpression "d") (.pow variableX (variableExpression "n")))

/-- `variableA + c x^2`, `d + f x^2`. -/
abbrev quadraticAPlusCTimesXSquared : Expr := sumExpression (variableExpression "a") (productExpression (variableExpression "c") (squareExpression variableX))

/-- `variableA + b x + c x^2`. -/
abbrev quadraticAPlusBTimesXPlusCTimesXSquared : Expr := sumExpression (sumExpression (variableExpression "a") (productExpression (variableExpression "b") variableX)) (productExpression (variableExpression "c") (squareExpression variableX))

/-- `2 c d - b e`. -/
abbrev twoCTimesDMinusBTimesE : Expr := sumExpression (productExpression (productExpression (.int 2) (variableExpression "c")) (variableExpression "d")) (productExpression (productExpression (.int (-1)) (variableExpression "b")) (variableExpression "e"))

/-- `c d^2 + a e^2`. -/
abbrev cTimesDSquaredPlusATimesESquared : Expr := sumExpression (productExpression (variableExpression "c") (squareExpression (variableExpression "d"))) (productExpression (variableExpression "a") (squareExpression (variableExpression "e")))

/-- `c d^2 - b d e + a e^2`. -/
abbrev cTimesDSquaredMinusBTimesDTimesEPlusATimesESquared : Expr :=
  sumExpression (sumExpression (productExpression (variableExpression "c") (squareExpression (variableExpression "d"))) (productExpression (productExpression (productExpression (.int (-1)) (variableExpression "b")) (variableExpression "d")) (variableExpression "e")))
    (productExpression (variableExpression "a") (squareExpression (variableExpression "e")))

/-- `(e x)^m`. -/
abbrev powerMOfETimesX : Expr := .pow (productExpression (variableExpression "e") variableX) (variableExpression "m")


/-- `(c + d x)^n (e + f x)^p`. -/
abbrev productOfLinearPowersNAndP : Expr :=
  productExpression (.pow linearCPlusDTimesX (variableExpression "n")) (.pow (sumExpression (variableExpression "e") (productExpression (variableExpression "f") variableX)) (variableExpression "p"))

/-- `b^2 - 4 a c`, `(b^2 - 4 a c)/(4 c)`, `(b + 2 c x)^2/(4 c)`. -/
abbrev discriminantOfQuadraticABC : Expr := sumExpression (squareExpression (variableExpression "b")) (productExpression (productExpression (productExpression (.int (-1)) (.int 4)) (variableExpression "a")) (variableExpression "c"))






















































































abbrev integerExpression (n : ℤ) : Expr := .int n




abbrev bTimesXSquaredPlusCTimesXFourth := _root_.OSR.Toolkit.sumExpression (_root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.variableExpression "b") (.pow _root_.OSR.Toolkit.variableX (_root_.OSR.Toolkit.integerExpression 2))) (_root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.variableExpression "c") (.pow _root_.OSR.Toolkit.variableX (_root_.OSR.Toolkit.integerExpression 4)))

abbrev sqrtOfBTimesXSquaredPlusCTimesXFourth := Expr.app2 .root _root_.OSR.Toolkit.bTimesXSquaredPlusCTimesXFourth (_root_.OSR.Toolkit.integerExpression 2)

abbrev reciprocalOfOneMinusBTimesXSquared := _root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.integerExpression 1) (_root_.OSR.Toolkit.reciprocalExpression (_root_.OSR.Toolkit.sumExpression (_root_.OSR.Toolkit.integerExpression 1) (_root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.integerExpression (-1)) (_root_.OSR.Toolkit.variableExpression "b")) (.pow _root_.OSR.Toolkit.variableX (_root_.OSR.Toolkit.integerExpression 2)))))

end

section
open OSR OSR.Calculus




abbrev arctangentExpression := Expr.app1 .arctan

abbrev hyperbolicArctangentExpression := Expr.app1 .arctanh


def rubiRepositoryRevision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"










abbrev rootExpression := Expr.app2 .root










end

section
open OSR OSR.Calculus Filter Topology




end

section
open OSR OSR.Calculus




















abbrev mPlusOneExpression := sumExpression (variableExpression "m") (.int 1)

abbrev logarithmOfCTimesX := Expr.app1 .ln (productExpression (variableExpression "c") (variableExpression "x"))








abbrev linearAPlusBTimesX := Expr.app2 .add (variableExpression "a") (productExpression (variableExpression "b") (variableExpression "x"))

abbrev powerMOfCTimesLinearPowerN := Expr.pow (productExpression (variableExpression "c") (.pow linearAPlusBTimesX (variableExpression "n"))) (variableExpression "m")

abbrev dTimesPowerMOfCTimesLinearPowerN := productExpression (variableExpression "d") powerMOfCTimesLinearPowerN

abbrev exponentialOfDTimesPowerMOfCTimesLinearPowerN := Expr.pow (variableExpression "F") dTimesPowerMOfCTimesLinearPowerN

abbrev nestedExponentialDerivativeDenominator := productExpression (productExpression (productExpression (variableExpression "b") (variableExpression "d")) powerMOfCTimesLinearPowerN) (.app1 .ln (variableExpression "F"))













abbrev fTimesProductOfLinearPowersPAndQ := productExpression (productExpression (variableExpression "f") (powerExpression linearAPlusBTimesX (variableExpression "p"))) (powerExpression linearCPlusDTimesX (variableExpression "q"))

abbrev fTimesProportionalLinearPowerPPlusQ := productExpression (productExpression (productExpression (powerExpression (variableExpression "b") (variableExpression "p")) (variableExpression "f")) (powerExpression (powerExpression (variableExpression "d") (variableExpression "p")) (.int (-1))))
    (powerExpression linearCPlusDTimesX (sumExpression (variableExpression "p") (variableExpression "q")))

abbrev uTimesPowerOfLogarithmOfETimesPower (B : Expr) := productExpression (variableExpression "u") (powerExpression (.app1 .ln (productExpression (variableExpression "e") (powerExpression B (variableExpression "r")))) (variableExpression "s"))






















end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology


def powerOfBinomialInXPowerN (a b : String) (k : Expr) : Expr :=
  .pow (.app2 .add (.var a) (.app2 .mul (.var b) xPowerN)) k

def productOfThreeBinomialPowersPKR (k : Expr) : Expr := .app2 .mul
  (.app2 .mul (powerOfBinomialInXPowerN "a" "b" (.var "p")) (powerOfBinomialInXPowerN "c" "d" k)) (powerOfBinomialInXPowerN "e" "f" (.var "r"))

def productOfThreeBinomialPowersPQMinusOneR : Expr := productOfThreeBinomialPowersPKR (.app2 .add (.var "q") (.int (-1)))

def powerPOfAPlusBTimesXSquared : Expr := .pow (.app2 .add (.var "a")
  (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")

def xPowerTimesPowerPOfAPlusBTimesXSquared (k : Expr) : Expr := .app2 .mul (.pow (.var "x") k) powerPOfAPlusBTimesXSquared

def variableTimesPowerMOfE (v : String) : Expr := .app2 .mul (.var v) (.pow (.var "e") (.var "m"))

end

section
open Calculus

def provenanceFromIntegrationRulesRevisionAndRubi (legacy locator revision : String) : Provenance :=
  { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := legacy,
      revision := some "f44efdaaed1da9f7200fc19564070cc7a1e490b5", license := some "MIT" },
    { name := "Rubi", locator, revision := some revision, license := some "MIT" }] }







end

section
open OSR OSR.Calculus Filter Topology





























































































































































































































end

section
open Calculus

def provenanceFromRecoveredIntegrationRulesAndRubi (legacy locator revision : String) : Provenance :=
  { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := legacy,
      revision := some "155e92f4dd42b84291dcd3516f4b932857923b98", license := some "MIT" },
    { name := "Rubi", locator, revision := some revision, license := some "MIT" }] }







end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def linearExpression (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

def powerMPlusOneOfLinearAB : Expr := .pow (linearExpression "a" "b") (.app2 .add (.var "m") (.int 1))


def reciprocalOfBTimesMPlusOne : Expr := .pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))

def threeLinearPowersByPartsBoundaryTerm : Expr := .app2 .mul (.app2 .mul powerMPlusOneOfLinearAB productOfLinearPowersNAndP) reciprocalOfBTimesMPlusOne

def derivativeOfLinearPower (a b k : String) : Expr := .app2 .mul (.app2 .mul (.var k)
  (.pow (linearExpression a b) (.app2 .add (.var k) (.int (-1))))) (.var b)

def threeLinearPowersByPartsRemainingIntegrand : Expr := .app2 .mul powerMPlusOneOfLinearAB (.app2 .add
  (.app2 .mul (derivativeOfLinearPower "c" "d" "n") (.pow (linearExpression "e" "f") (.var "p")))
  (.app2 .mul (.pow (linearExpression "c" "d") (.var "n")) (derivativeOfLinearPower "e" "f" "p")))

def negativeReciprocalOfBTimesMPlusOne : Expr := .app2 .mul (.int (-1)) reciprocalOfBTimesMPlusOne

def halfLogarithmOfSquare (u : Expr) : Expr :=
  .app2 .mul (.app1 .ln (.app2 .mul u u)) (.pow (.int 2) (.int (-1)))

def aPlusBTimesLogarithmOfCTimesPowerN (u : Expr) : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b")
  (.app1 .ln (.app2 .mul (.var "c") (.pow u (.var "n")))))

def powerPOfAPlusBTimesLogarithmOfCTimesPowerN (u : Expr) : Expr := .pow (aPlusBTimesLogarithmOfCTimesPowerN u) (.var "p")

end

section
open OSR OSR.Calculus Filter Topology

abbrev variableA : Expr := .var "a"


abbrev variableN : Expr := .var "n"



abbrev integerOne : Expr := .int 1


abbrev integerTwo : Expr := .int 2


abbrev aTimesX := productExpression variableA variableX

abbrev halfOfNMinusOne := productExpression (sumExpression variableN (productExpression integerNegativeOne integerOne)) (reciprocalExpression integerTwo)

abbrev halfOfNPlusOne := productExpression (sumExpression variableN integerOne) (reciprocalExpression integerTwo)

abbrev exponentialOfNTimesArctanhOfAx := Expr.app1 .exp (productExpression variableN (.app1 .arctanh aTimesX))

abbrev powerOfOnePlusAxToHalfOfNPlusOne := Expr.pow (sumExpression integerOne aTimesX) halfOfNPlusOne

abbrev powerOfOneMinusAxTimesSqrtOfOneMinusASquaredXSquared := productExpression (.pow (sumExpression integerOne (productExpression (productExpression integerNegativeOne variableA) variableX)) halfOfNMinusOne)
  (.app2 .root (sumExpression integerOne (productExpression (productExpression integerNegativeOne (.pow variableA integerTwo)) (.pow variableX integerTwo))) integerTwo)

def rubiFileExponentialsOfInverseHyperbolicTangent := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m"


end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def antiderivativeOfReciprocalCubicBinomialPower : Expr :=
  let x := Expr.var "x"
  let pair := fun u v => Expr.app2 .mul (.var u) (.var v)
  let step := fun n u v => Expr.app2 .add (.app2 .mul (.int n) u) (.app2 .mul x v)
  let cubic := Expr.app2 .mul (.int 3) (pair "c" "e")
  let quad := step 4 (.app2 .add (pair "b" "e") (pair "c" "d")) cubic
  let lin := step 6 (.app2 .add (pair "a" "e") (pair "b" "d")) quad
  .app2 .div (.app2 .mul x (step 12 (pair "a" "d") lin)) (.int 12)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def aPowerM : Expr := .pow (.var "a") (.var "m")

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def xPower (k : String) : Expr := .pow (.var "x") (.var k)

def powerPOfTrinomialInXPowerN : Expr := .pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (xPower "n")))
  (.app2 .mul (.var "c") (xPower "n2"))) (.var "p")

def xPowerTimesPowerPOfTrinomialInXPowerN (k : Expr) : Expr := .app2 .mul (.pow (.var "x") k) powerPOfTrinomialInXPowerN

def variableTimesPowerMOfF (k : String) : Expr := .app2 .mul (.var k) (.pow (.var "f") (.var "m"))

def mPlusNExpression : Expr := .app2 .add (.var "m") (.var "n")

def quotientOfVariables (b d : String) : Expr := .app2 .mul (.var d) (.pow (.var b) (.int (-1)))

def linearRemainderAfterDivision (a b c d : String) : Expr := .app2 .sub (.var c) (.app2 .mul (.var a) (quotientOfVariables b d))

def linearRemainderCombinationOfIntegrals (a b c d : String) : Expr := .app2 .add
  (.app2 .mul (linearRemainderAfterDivision a b c d) (.var "I1")) (.app2 .mul (quotientOfVariables b d) (.var "I2"))

def exponentPlusOne (k : String) : Expr := .app2 .add (.var k) (.int 1)

def exponentMinusOne (k : String) : Expr := .app2 .add (.var k) (.int (-1))

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def productOfLinearPowersKAndP (k : Expr) : Expr :=
  .app2 .mul (.pow (linearExpression "c" "d") k) (.pow (linearExpression "e" "f") (.var "p"))

def powerOfAPlusBTimesFunction (op : UnaryOperation) (k : String) (u : Expr) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 op u))) (.var k)

def powerMOfLinearEF : Expr := .pow (linearExpression "e" "f") (.var "m")

def powerMOfLinearDE : Expr := .pow (linearExpression "d" "e") (.var "m")

def productOfLinearPowersMAndN : Expr := .app2 .mul powerMOfLinearDE (.pow (linearExpression "f" "g") (.var "n"))

def aPowerP : Expr := .pow (.var "a") (.var "p")

def exponentialOfNTimesArctanhOfCTimesExpression (u : Expr) : Expr := .app1 .exp (.app2 .mul (.var "n")
  (.app1 .arctanh (.app2 .mul (.var "c") u)))

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def reciprocalOfProductOfLinearFactors : Expr := .app2 .mul (.int 1)
  (.pow (.app2 .mul (linearExpression "a" "b") (linearExpression "c" "d")) (.int (-1)))

def bcMinusAd : Expr := .app2 .sub (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))

def productOfLinearPowersMNMinusOneP : Expr := .app2 .mul (.app2 .mul (.pow (linearExpression "a" "b") (.var "m"))
  (.pow (linearExpression "c" "d") (.app2 .add (.var "n") (.int (-1))))) (.pow (linearExpression "e" "f") (.var "p"))

def cTimesFirstPlusDTimesSecondIntegral : Expr := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))

def integrandsOfLinearFactorSplit : List (String × Expr) := [("I1", productOfLinearPowersMNMinusOneP), ("I2", .app2 .mul (.var "x") productOfLinearPowersMNMinusOneP)]

/-- The twelve disjunctions shared by both pairs, in source order. -/
def conditionsTwiceExponentOrExponentSumsAreIntegers : List Condition :=
  ["m", "n", "p"].flatMap fun k =>
    [Expr.var "m", .app2 .add (.var "n") (.var "p")].flatMap fun u =>
      [Expr.var "p", .app2 .add (.var "m") (.var "n")].map fun v =>
        .or (.or (.int (.app2 .mul (.int 2) (.var k))) (.int u)) (.int v)

def linearABTimesLinearPowersKAndP (k : Expr) : Expr := .app2 .mul
  (.app2 .mul (linearExpression "a" "b") (.pow (linearExpression "c" "d") k)) (.pow (linearExpression "e" "f") (.var "p"))

def quotientDByBPowerQ : Expr := .pow (quotientOfVariables "b" "d") (.var "q")

def binomialPowerPPlusQTimesBinomialPowerR : Expr := .app2 .mul (powerOfBinomialInXPowerN "a" "b" (.app2 .add (.var "p") (.var "q")))
  (powerOfBinomialInXPowerN "e" "f" (.var "r"))

def productOfBinomialPowersQAndR : Expr := .app2 .mul (powerOfBinomialInXPowerN "c" "d" (.var "q")) (powerOfBinomialInXPowerN "e" "f" (.var "r"))


def productOfBinomialPowersKAndQ (k : Expr) := Expr.app2 .mul (powerOfBinomialInXPowerN "a" "b" k) (powerOfBinomialInXPowerN "c" "d" (.var "q"))

def productOfBinomialPowersPAndQTimesBinomial : Expr := .app2 .mul (productOfBinomialPowersKAndQ (.var "p"))
  (.app2 .add (.var "e") (.app2 .mul (.var "f") xPowerN))

def integrandsOfBinomialPowersPAndPPlusOne : List (String × Expr) := [("I1", productOfBinomialPowersKAndQ (.var "p")), ("I2", productOfBinomialPowersKAndQ (exponentPlusOne "p"))]

def productOfThreeLinearPowers (m n : Expr) : Expr := .app2 .mul
  (.app2 .mul (.pow (linearExpression "a" "b") m) (.pow (linearExpression "c" "d") n)) (.pow (linearExpression "e" "f") (.var "p"))

def integrandsWithMiddleLinearPowerLowered : List (String × Expr) :=
  [("I1", productOfThreeLinearPowers (.var "m") (exponentMinusOne "n")), ("I2", productOfThreeLinearPowers (exponentPlusOne "m") (exponentMinusOne "n"))]

def dxPowerMTimesPowerOfLogarithmTerm (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
  (.pow (aPlusBTimesLogarithmOfCTimesPowerN (.var "x")) k)

def bTimesNTimesPPlusOne : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "n")) (exponentPlusOne "p")

def dxPowerMTimesLogarithmTermPowerPPlusOne : Expr := dxPowerMTimesPowerOfLogarithmTerm (exponentPlusOne "p")

def logarithmPowerRaisingBoundaryTerm : Expr := .app2 .mul (.app2 .mul (.var "x") dxPowerMTimesLogarithmTermPowerPPlusOne) (.pow bTimesNTimesPPlusOne (.int (-1)))

def logarithmPowerRaisingCoefficient : Expr := .app2 .mul (.app1 .neg (exponentPlusOne "m")) (.pow bTimesNTimesPPlusOne (.int (-1)))

end

section
open OSR OSR.Calculus






abbrev aTimesVPlusBTimesLogarithmOfZ := productExpression (variableExpression "a") (sumExpression (variableExpression "v") (productExpression (variableExpression "b") (logarithmExpression (variableExpression "z"))))

abbrev aTimesV := productExpression (variableExpression "a") (variableExpression "v")

abbrev aTimesBTimesLogarithmOfF := productExpression (productExpression (variableExpression "a") (variableExpression "b")) (logarithmExpression (variableExpression "F"))

abbrev uTimesExponentialOfAVPlusLogarithmTerm := productExpression (variableExpression "u") (powerExpression (variableExpression "F") aTimesVPlusBTimesLogarithmOfZ)

abbrev uTimesExponentialTimesPowerOfZ := productExpression (productExpression (variableExpression "u") (powerExpression (variableExpression "F") aTimesV)) (powerExpression (variableExpression "z") aTimesBTimesLogarithmOfF)

end

section
open OSR OSR.Calculus Filter Topology


abbrev aTimesLogarithmOfVariable (s : String) := Expr.app2 .mul (variableExpression "a") (.app1 .ln (variableExpression s))

abbrev variableToThePowerATimesLogarithm (s t : String) := Expr.pow (variableExpression s) (aTimesLogarithmOfVariable t)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def exPowerMTimesBinomialPower (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))
  (powerOfBinomialInXPowerN "a" "b" k)

def exPowerMTimesBinomialPowerPTimesBinomial : Expr := .app2 .mul (exPowerMTimesBinomialPower (.var "p"))
  (.app2 .add (.var "c") (.app2 .mul (.var "d") xPowerN))

def integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne : List (String × Expr) := [("I1", exPowerMTimesBinomialPower (.var "p")), ("I2", exPowerMTimesBinomialPower (exponentPlusOne "p"))]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def powerPOfQuadraticABC : Expr := .pow (.app2 .add (linearExpression "a" "b")
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")

def linearPowerTimesPowerPOfQuadraticABC (k : Expr) : Expr := .app2 .mul (.pow (linearExpression "d" "e") k) powerPOfQuadraticABC

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def fourACMinusBSquared : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))
  (.app2 .mul (.var "b") (.var "b"))

def twoAEMinusBD : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e"))
  (.app2 .mul (.var "b") (.var "d"))

def bEMinusTwoCD : Expr := .app2 .sub (.app2 .mul (.var "b") (.var "e"))
  (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))

def reciprocalOfPPlusOneTimesFourACMinusBSquared : Expr := .pow (.app2 .mul (exponentPlusOne "p") fourACMinusBSquared) (.int (-1))

def powerPPlusOneOfQuadraticABC : Expr := .pow (.app2 .add (linearExpression "a" "b")
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (exponentPlusOne "p")

def quadraticPowerRaisingBoundaryTerm : Expr := .app2 .mul (.app2 .mul
  (.app2 .add twoAEMinusBD (.app2 .mul bEMinusTwoCD (.var "x"))) powerPPlusOneOfQuadraticABC) reciprocalOfPPlusOneTimesFourACMinusBSquared

def quadraticPowerRaisingCoefficient : Expr := .app2 .mul (.app2 .mul
  (.app2 .sub (.int (-3)) (.app2 .mul (.int 2) (.var "p"))) bEMinusTwoCD) reciprocalOfPPlusOneTimesFourACMinusBSquared

def linearEPlusFTimesX : Expr := linearExpression "e" "f"

def powerPOfGTimesCosine : Expr := .pow (.app2 .mul (.var "g") (.app1 .cos linearEPlusFTimesX)) (.var "p")

def linearInSineOfEPlusFTimesX (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.app1 .sin linearEPlusFTimesX))

def productOfLinearInSinePowers (m n : Expr) : Expr := .app2 .mul (.pow (linearInSineOfEPlusFTimesX "a" "b") m) (.pow (linearInSineOfEPlusFTimesX "c" "d") n)

def cosinePowerTimesLinearInSinePowers (m n : Expr) : Expr := .app2 .mul (.app2 .mul powerPOfGTimesCosine (.pow (linearInSineOfEPlusFTimesX "a" "b") m))
  (.pow (linearInSineOfEPlusFTimesX "c" "d") n)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

def bTimesFTimesMPlusOne : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "f")) (exponentPlusOne "m")

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.IntegrationFindings Filter Topology










def rubiLocatorIntegrandSimplification : String := "rubi:9 Miscellaneous/9.1 Integrand simplification rules"

/-- `c ln(c x^n)` as converted: `Log[c x^n]`. -/
abbrev logarithmOfCoefficientTimesXPower (c n : String) : Expr := logarithmExpression (productExpression (variableExpression c) (.pow variableX (variableExpression n)))




/-- `m ≠ -1`. -/
abbrev conditionNotMinusOne (m : String) : Condition := .ne (variableExpression m) (.int (-1))

/-- `variableA + b log(c x^n)`. -/
abbrev aPlusBTimesLogarithmOfCTimesXPowerN : Expr := sumExpression (variableExpression "a") (productExpression (variableExpression "b") (logarithmOfCoefficientTimesXPower "c" "n"))

end

end OSR.Toolkit
