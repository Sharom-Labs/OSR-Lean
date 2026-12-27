module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Toolkit.PartialFractions
public import OSR.Toolkit.PowersAsBinomialSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Finite binomial expansions and distinct poles of the affine pair -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit

/-- Expand the two affine powers of a common nonnegative integer order. -/
def rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion : CalculusRule :=
  let source := rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting
  let orders := [.int (.var "m"), .ge (.var "m") (.int 0)]
  { source with
    id := "integration.rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion"
    integrals := [("I1", source.body.withBinomialSums orders)]
    offCutComplex := []
    description := "Multiply out both affine powers without changing the inverse-function weight"
    conditions := orders }

noncomputable def rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion.heads : List HeadSemantics := [Heads.binomialSum]

theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion_holds_real :
    rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion.HoldsForAllExponentsWithHeads rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion_holds_complex :
    rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion.HoldsForAllExponentsWithHeads rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithPairedAffineBinomialExpansion.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

/-- A negative common order with distinct affine factors has only single-pole terms. -/
def rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles : CalculusRule :=
  { rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting with
    id := "integration.rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles"
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
      (Expr.partialFractions (.linearFactor "d" "e") (.linearFactor "f" "g")
      (.app2 .mul (.int (-1)) (.var "g")) (.var "e") (.linearDeterminant "d" "e" "f" "g") "m" "m"))]
    offCutComplex := []
    description := "Separate the two negative affine powers into single-pole binomial sums"
    conditions := [.int (.var "m"), .gt (.int 0) (.var "m"),
      .ne (.linearDeterminant "d" "e" "f" "g") (.int 0)] }

noncomputable def rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles.heads : List HeadSemantics := [Heads.binomial, Heads.finiteSum]

theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles_holds_real :
    rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles.HoldsForAllExponentsWithHeads rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_linear_partial_fractions "d" "e" "f" "g" "m" "m" {} (by decide)

theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles_holds_complex :
    rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles.HoldsForAllExponentsWithHeads rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingWithDistinctAffinePoles.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_linear_partial_fractions "d" "e" "f" "g" "m" "m" {} (by decide)

end OSR.Rubi
