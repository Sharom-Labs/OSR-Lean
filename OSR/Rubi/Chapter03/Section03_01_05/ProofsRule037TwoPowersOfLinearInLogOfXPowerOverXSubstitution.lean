module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: the substitution `y = ln(c x ^ n)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `(a + b y) ^ p (d + e y) ^ q`. -/
def Section03_01_05.twoLinearPowers (y : Expr) : Expr := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") y)) (.var "p"))
  (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") y)) (.var "q")))

theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution_holds_real : rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution.HoldsForAllExponentsWithHeads rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_log_substitution_real (H' := Section03_01_05.twoLinearPowers (.app1 .ln cTimesXToTheN)) (H := Section03_01_05.twoLinearPowers (.var "x")) rfl
    (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution.heads]) (by simp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution])
    fun E env v => by
      simp [Section03_01_05.twoLinearPowers, DefinedWithPowers, evalWithPowers]
      tauto

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution_holds_complex : rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution.HoldsForAllExponentsWithHeads rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_ln_complex (H' := Section03_01_05.twoLinearPowers (.app1 .ln cTimesXToTheN)) (H := Section03_01_05.twoLinearPowers (.var "x")) rfl
    (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution.heads]) (by simp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution]) (by simp [rubi03_01_05Rule037TwoPowersOfLinearInLogOfXPowerOverXSubstitution]) (by decide)
    (by decide)
    fun E env v => by
      simp [Section03_01_05.twoLinearPowers, DefinedWithPowers, evalWithPowers]
      tauto

end OSR.Rubi
