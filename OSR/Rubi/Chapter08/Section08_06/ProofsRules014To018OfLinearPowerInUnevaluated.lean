module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.StatedRules012To019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads, Heads.logGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule014LinearPowerTimesLogGammaUnevaluated.heads, Heads.logGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads, Heads.polyGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_06Rule018LinearPowerTimesPolygammaUnevaluated.heads, Heads.polyGamma], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi
