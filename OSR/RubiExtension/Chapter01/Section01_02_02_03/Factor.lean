module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.Factor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.StationaryTangent

@[expose] public section

namespace OSR.RubiExtension.Trinomials.Unweighted

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open Written (add mul neg sq root x a c pwr product)

def carrier : Expr := .pow (Written.add (.var "d") (Written.mul (.var "e") (Written.sq Written.x))) (.var "q")
def vars := ["a", "b", "c", "d", "e", "p", "q"]

def integerRealRule : CalculusRule :=
  Written.integerEvenFor "integration.rubiExtension01_02_02_03FactorIntegerReal" carrier ["d", "e", "q", "a", "c", "p"]

theorem integerRealRule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] integerRealRule .real := by
  exact ⟨by simp [AllHeadsHaveMeaning], fun E _ => Written.integer_even_real E _ _ _⟩

theorem integerRealRule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] integerRealRule .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  exact ⟨by simp [AllHeadsHaveMeaning], fun E _ => Written.integer_even_complex E _ _ _⟩

def negativeEvenRule : CalculusRule :=
  Written.negativeEvenFor carrier ["a", "c", "d", "e", "p", "q"] "01_02_02_03"

theorem negative_even_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] negativeEvenRule .real :=
  Written.negative_even_for_holds_real _ _ _

def integerGeneralRule : CalculusRule := Written.integerFor "IntegerGeneral" carrier vars "01_02_02_03"

theorem integer_general_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] integerGeneralRule .real :=
  Written.integer_for_holds_real _ _ _ _

theorem integer_general_rule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] integerGeneralRule .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  exact ⟨by simp [AllHeadsHaveMeaning], fun E _ => Written.integer_for_complex E _ _ _ _⟩

def positiveRealRule : CalculusRule := Written.positiveRealFor carrier vars "01_02_02_03"

def negativeRealRule : CalculusRule := Written.negativeRealFor carrier vars "01_02_02_03"

theorem positive_real_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] positiveRealRule .real :=
  Written.positive_real_for_holds_real _ _ _

theorem negative_real_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] negativeRealRule .real :=
  Written.negative_real_for_holds_real _ _ _

/-- The local quotient retains the sign lost by taking the two absolute factors. -/
def realRule : CalculusRule := Written.realFor carrier vars "01_02_02_03"

/-- The local quotient retains the phase lost by distributing the quartic power. -/
def complexRule : CalculusRule := Written.complexFor carrier vars "01_02_02_03"

theorem realRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] realRule .real :=
  Written.realFor_holds_real carrier vars "01_02_02_03"

theorem complexRule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] complexRule .complex :=
  Written.complexFor_holds_complex carrier vars "01_02_02_03"

def complexEvenRule : CalculusRule :=
  Written.complexShape true carrier ["a", "c", "d", "e", "p", "q"] "01_02_02_03"

theorem complex_even_rule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] complexEvenRule .complex :=
  Written.complex_shape_holds_complex true _ _ _

def positiveEvenRule : CalculusRule :=
  Written.positiveEvenFor carrier ["a", "c", "d", "e", "p", "q"] "01_02_02_03"

theorem positive_even_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] positiveEvenRule .real :=
  Written.positive_even_for_holds_real _ _ _

end OSR.RubiExtension.Trinomials.Unweighted
