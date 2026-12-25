module

public import OSR.Rubi.Chapter03.Section03_01_02.ProofsRules001To011OfXPower
import OSR.Semantics -- shake: keep

meta import OSR.Semantics -- shake: keep
meta import OSR.Rubi.Chapter03.Section03_01_02.ProofsRules001To011OfXPower

@[expose] public section

/-! Proof promotion for a previously unproved substitution rule. -/

#check OSR.Rubi.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents
#check OSR.Rubi.rubi03_01_02Rule002PowerOfLinearInLogOfXPowerOverXSubstitutionNondegenerate_not_holds_complex_integer_exponents
#check OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents
#check OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate_holds_complex_integer_exponents

#guard (OSR.Registry.mappingAssurance OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.symbols .real).certifiable
#guard (OSR.Registry.mappingAssurance OSR.Rubi.rubi03_01_02Rule007XPowerOverLogOfXPowerSubstitutionNondegenerate.symbols .complex).certifiable
