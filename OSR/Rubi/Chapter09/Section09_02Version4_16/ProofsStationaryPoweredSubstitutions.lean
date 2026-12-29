module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02Version4_16.StatedVersion4_16Rules001To018
import OSR.Toolkit.StationaryPoweredSubstitution

@[expose] public section

/-! At a stationary power substitution, a defined source need not have an open target chart. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Restore the written balance without assuming a target neighborhood or a nonzero divisor. -/
def rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:12"
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))] }

noncomputable def rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedLeftPoweredCoordinate_not_holds_real

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule012FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedLeftPoweredCoordinate_not_holds_complex

/-- Restore the written balance without assuming a target neighborhood or a nonzero divisor. -/
def rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:13"
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))] }

noncomputable def rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedLeftPoweredCoordinate_not_holds_real

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule013FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedLeftPoweredCoordinate_not_holds_complex

/-- Restore the written balance without assuming a target neighborhood or a nonzero divisor. -/
def rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:14"
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.var "b")] }

noncomputable def rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedRightPoweredCoordinate_not_holds_real

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule014FunctionOfProductOfFunctionAndFunctionPowerTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedRightPoweredCoordinate_not_holds_complex

/-- Restore the written balance without assuming a target neighborhood or a nonzero divisor. -/
def rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:15"
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))] }

noncomputable def rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedLeftPoweredCoordinate_not_holds_real

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule015FunctionOfProductOfFunctionPowerAndFunctionTimesFunctionPowerTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedLeftPoweredCoordinate_not_holds_complex

/-- Restore the written balance without assuming a target neighborhood or a nonzero divisor. -/
def rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:16"
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))] }

noncomputable def rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedBothPoweredCoordinate_not_holds_real

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule016FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedBothPoweredCoordinate_not_holds_complex

/-- Restore the written balance without assuming a target neighborhood or a nonzero divisor. -/
def rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:17"
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))] }

noncomputable def rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedBothPoweredCoordinate_not_holds_real

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule017FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedBothPoweredCoordinate_not_holds_complex

/-- Restore the written balance without assuming a target neighborhood or a nonzero divisor. -/
def rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted : CalculusRule := { rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitution with
  id := "integration.rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:18"
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1)))] }

noncomputable def rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.derivative]

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_real :
    ¬ rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .real :=
  unguardedBothPoweredCoordinate_not_holds_real

/-- At `x = 0`, `a = b = 1`, `p = q = 0`, `f = g = 1`, and `u`
defined only at `1`, the source has a value everywhere but the written
residual has no target neighborhood. This is not a branch cut. -/
theorem rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi09_02Version4_16Rule018FunctionOfTwoFunctionPowersTimesTwoFunctionPowersTimesSumOfDerivativeAndFunctionSubstitutionAsPrinted.heads .complex :=
  unguardedBothPoweredCoordinate_not_holds_complex

end OSR.Rubi
