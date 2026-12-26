module

public import OSR.Core.Calculus -- shake: keep (Lean needs it here; no declaration says why)
public import OSR.Toolkit.MiscellaneousAlgebraic -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section
noncomputable section

/-! # Section 1.1.3.4: conditions that two reductions have in common. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Nonzero denominator condition for the derived rule. -/
def Section01_01_03_04.conditionAETimesMPlusOneNonzero : Condition :=
  .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e"))
    (.app2 .add (.var "m") (.int 1))) (.int 0)

/-- Exponent relation required by the integration identity. -/
def Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero : Condition :=
  .eq (.app2 .add (.app2 .add (.var "m")
    (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0)

end

end OSR.Rubi
