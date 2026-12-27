module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules037To045
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # MonomialSubstitutionWithDivisor -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

def rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor : CalculusRule := { rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitution with
    id := "integration.rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor"
    conditions := [.ne (.var "m") (.int (-1))] }

noncomputable def rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.heads : List HeadSemantics := []

theorem rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.x rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.conditions rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.body rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.result
      rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.integrals rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => add_one_ne_zero_of_ne_neg_one_condition (hc _
  (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc v hv => .mul_factor (.fn _ (.cons .power_succ_self .nil)) (fun _ => eval_power_self)

theorem rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.heads rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.heads], fun E _ =>
    rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.heads rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor.heads], fun E _ =>
    rubi09_03Rule037FunctionOfXPowerTimesXPowerSubstitutionWithJacobianDivisor_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩


end

end OSR.Rubi
