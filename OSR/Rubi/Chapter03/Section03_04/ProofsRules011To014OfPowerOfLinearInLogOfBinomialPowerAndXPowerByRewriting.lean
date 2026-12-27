module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 3.4: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.conditions rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.body rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.result rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.integrals :=
  L.reductionHolds_mul_const_pow_div_pow "f" "m" [] (by decide) (.of_succ_div_int L "n" (by decide))

theorem rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_real : rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_complex : rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule011XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.conditions rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.body rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.result rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.integrals :=
  L.reductionHolds_mul_const_pow_div_pow "f" "m" [] (by decide) (.of_nint L A "n" (by decide))

theorem rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_real : rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws InterpretationLaws.real NonintegerPowerImpliesAllPowers.real

theorem rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_complex : rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule014XPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex NonintegerPowerImpliesAllPowers.complex

end OSR.Rubi
