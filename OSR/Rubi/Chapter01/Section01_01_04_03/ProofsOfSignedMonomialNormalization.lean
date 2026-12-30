module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedRules002To008
import OSR.Rubi.Chapter01.Section01_01_04_03.ProofsRule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting
import OSR.Toolkit.RealScaleFromNonintegerCoordinateOrder

/-! # The written monomial split at either scale sign -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Restore the release selectors, with `IntPart` represented by an
arbitrary integer split, and without the added guard on the scale. -/
def rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAsWritten : CalculusRule :=
  { rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting with
    id := rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.id ++ "AsWritten"
    conditions := [.int (.fn "k1" (.args [(.var "m")])), .nint (.var "n"),
      .nint (.var "p"), .ne (.var "k") (.var "j"),
      .int (.app2 .div (.var "j") (.var "n")),
      .int (.app2 .div (.var "k") (.var "n")),
      .ne (.var "m") (.int (-1)), .int (.app2 .div (.var "n") (.app2 .add (.var "m") (.int 1)))] }

def rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAsWritten.heads : List HeadSemantics := []

/-- The written noninteger coordinate order forces `x>0` on the source.
The printed scaled monomial then supplies the old sign guard itself. -/
theorem rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAsWritten_holds_real :
    rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAsWritten.HoldsForAllExponentsWithHeads
      rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAsWritten.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAsWritten.heads], fun E hE => ?_⟩
  intro env hc t ht
  have hp := ht.self_of_nhds
  have hold := (rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_real).2 E
    (show E.Admits HeadSemantics.real rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads from by
      simpa [rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAsWritten.heads] using hE)
  refine hold env ?_ t ht
  simp [rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingAsWritten, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Function.update, intValue?_eq_some_iff] at hc hp ⊢
  have hsv := signed_scale_from_noninteger_coordinate_order E (c := env "e") (x := t) (m := env "m")
    (n := env "n") (by tauto) hp.2.1 hp.1.1
  tauto

end OSR.Rubi
