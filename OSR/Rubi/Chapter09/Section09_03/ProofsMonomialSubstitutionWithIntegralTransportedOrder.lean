module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Monomial substitution with an integer transported order -/

namespace OSR.Rubi

/-! Rules that only undo a linear substitution. -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder : CalculusRule := { rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitution with
    id := "integration.rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder"
    conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "k") (.int (-1))))] }

noncomputable def rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.heads : List HeadSemantics := []

theorem rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.x rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.conditions rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.body rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.result
      rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.integrals rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.substs :=
  substitutionHoldsForAllExponents_power K A "k" (by decide) (fun _ hc => K.env_ne_zero_of_int_div_condition (hc _
  (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hn v hv => .mul_left_swapped (.fn _ (.cons .pow_eq_var_of_power_substitution .nil)) (.pow_of_power_substitution K A hv (hc _
    (List.mem_of_getElem? (i := 0) rfl)) hn)

theorem rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.heads rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.heads], fun E _ =>
    rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.heads rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder.heads], fun E _ =>
    rubi09_03Rule054FunctionOfXPowerTimesXPowerSubstitutionWithIntegralTransportedOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end OSR.Rubi
