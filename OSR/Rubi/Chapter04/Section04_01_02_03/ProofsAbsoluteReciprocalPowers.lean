module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.RealTrigReciprocalDistribution
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Redistribute the two powers without a paired sign condition. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit

/-- Clear the reciprocal base and redistribute its exponent on absolute bases. -/
def rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAbsoluteBases : CalculusRule :=
  distributedPowerRule rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting
    (.pow (distributedDirectBase false) (.var "p")) (.pow (distributedInverseBase false) (.var "n"))
    (.pow (.app1 .abs (distributedDirectBase false)) (.app2 .sub (.var "p") (.var "n")))
    (absoluteParameterPower (distributedClearedBase false) "n")
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (nestedTrigBase (reciprocalPairDirect false)))) (.var "m"))

theorem rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAbsoluteBases_holds_real :
    rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAbsoluteBases.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  distributedPowerRule_holds _ _ _ _ _ _ rfl rfl rfl (by decide) (reciprocal_pair_factor_replacement false)

theorem rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAbsoluteBases_instance :
    ReciprocalDistributionExample rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingAbsoluteBases :=
  reciprocal_distribution_example _ false rfl rfl

end OSR.Rubi
