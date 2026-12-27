module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_03.StatedRules001To008
public import OSR.Toolkit.RealTrigReciprocalDistribution
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Redistribute the two powers without a paired sign condition. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit

/-- Clear the reciprocal base and redistribute its exponent on absolute bases. -/
def rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAbsoluteBases : CalculusRule :=
  distributedPowerRule rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting
    (.pow (distributedDirectBase true) (.var "p")) (.pow (distributedInverseBase true) (.var "n"))
    (.pow (.app1 .abs (distributedDirectBase true)) (.app2 .sub (.var "p") (.var "n")))
    (absoluteParameterPower (distributedClearedBase true) "n")
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (nestedTrigBase (reciprocalPairDirect true)))) (.var "m"))

theorem rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAbsoluteBases_holds_real :
    rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAbsoluteBases.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  distributedPowerRule_holds _ _ _ _ _ _ rfl rfl rfl (by decide) (reciprocal_pair_factor_replacement true)

theorem rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAbsoluteBases_instance :
    ReciprocalDistributionExample rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingAbsoluteBases :=
  reciprocal_distribution_example _ true rfl rfl

end OSR.Rubi
