module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.PartialFractions
public import OSR.Toolkit.PowersAsBinomialSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Finite binomial expansions and distinct poles of the affine pair -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit

/-- Expand the two affine powers of a common nonnegative integer order. -/
def rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion : CalculusRule :=
  let source := rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated
  let orders := [.int (.var "m"), .ge (.var "m") (.int 0)]
  { source with
    id := "integration.rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion"
    integrals := [("I1", source.body.withBinomialSums orders)]
    offCutComplex := []
    description := "Multiply out both affine powers without changing the inverse-function weight"
    conditions := orders }

noncomputable def rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion.heads : List HeadSemantics := [Heads.binomialSum]

theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion_holds_real :
    rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion.HoldsForAllExponentsWithHeads rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion_holds_complex :
    rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion.HoldsForAllExponentsWithHeads rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithPairedAffineBinomialExpansion.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

/-- Expand the two affine powers of a common nonnegative integer order. -/
def rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion : CalculusRule :=
  let source := rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated
  let orders := [.int (.var "m"), .ge (.var "m") (.int 0)]
  { source with
    id := "integration.rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion"
    integrals := [("I1", source.body.withBinomialSums orders)]
    offCutComplex := []
    description := "Multiply out both affine powers without changing the inverse-function weight"
    conditions := orders }

noncomputable def rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion.heads : List HeadSemantics := [Heads.binomialSum]

theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion_holds_real :
    rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion.HoldsForAllExponentsWithHeads rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion_holds_complex :
    rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion.HoldsForAllExponentsWithHeads rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithPairedAffineBinomialExpansion.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

/-- A negative common order with distinct affine factors has only single-pole terms. -/
def rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles : CalculusRule :=
  { rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated with
    id := "integration.rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles"
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
      (Expr.partialFractions (.linearFactor "d" "e") (.linearFactor "f" "g")
      (.app2 .mul (.int (-1)) (.var "g")) (.var "e") (.linearDeterminant "d" "e" "f" "g") "m" "m"))]
    offCutComplex := []
    description := "Separate the two negative affine powers into single-pole binomial sums"
    conditions := [.int (.var "m"), .gt (.int 0) (.var "m"),
      .ne (.linearDeterminant "d" "e" "f" "g") (.int 0)] }

noncomputable def rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles_holds_real :
    rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles.HoldsForAllExponentsWithHeads rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_linear_partial_fractions "d" "e" "f" "g" "m" "m" {} (by decide)

theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles_holds_complex :
    rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles.HoldsForAllExponentsWithHeads rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluatedWithDistinctAffinePoles.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_linear_partial_fractions "d" "e" "f" "g" "m" "m" {} (by decide)

/-- A negative common order with distinct affine factors has only single-pole terms. -/
def rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles : CalculusRule :=
  { rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated with
    id := "integration.rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles"
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
      (Expr.partialFractions (.linearFactor "d" "e") (.linearFactor "f" "g")
      (.app2 .mul (.int (-1)) (.var "g")) (.var "e") (.linearDeterminant "d" "e" "f" "g") "m" "m"))]
    offCutComplex := []
    description := "Separate the two negative affine powers into single-pole binomial sums"
    conditions := [.int (.var "m"), .gt (.int 0) (.var "m"),
      .ne (.linearDeterminant "d" "e" "f" "g") (.int 0)] }

noncomputable def rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles_holds_real :
    rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles.HoldsForAllExponentsWithHeads rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_linear_partial_fractions "d" "e" "f" "g" "m" "m" {} (by decide)

theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles_holds_complex :
    rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles.HoldsForAllExponentsWithHeads rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluatedWithDistinctAffinePoles.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_linear_partial_fractions "d" "e" "f" "g" "m" "m" {} (by decide)

end OSR.Rubi
