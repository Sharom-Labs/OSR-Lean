module

public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsAtVanishingWeightedDegree
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Two-binomial power reductions without a weighted-order divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

open OSR.Toolkit.BinomialOrderSplitting

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted with
    id := rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted with
    id := rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted with
    id := rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted with
    id := rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted with
    id := rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted with
    id := rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
