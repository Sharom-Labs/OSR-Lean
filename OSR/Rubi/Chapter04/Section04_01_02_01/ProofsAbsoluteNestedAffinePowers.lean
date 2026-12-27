module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules024To099
public import OSR.Toolkit.RealNestedAffinePower
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Flatten nested trigonometric powers while retaining the affine weight. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower

/-- The residual uses an absolute base and retains the original affine power. -/
def rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAbsoluteBase : CalculusRule :=
  trailingNestedRealPowerReduction rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewriting
    (.app2 .mul (.var "d") (nestedTrigBase (TrigMonomial.sin).op)) "c" "p" "n" (nestedAffineTrigWeight .sin)

theorem rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAbsoluteBase_holds_real :
    rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  trailingNestedRealPowerReduction_holds _ _ _ _ _ _ (by decide) (by decide) (by decide)
    rfl rfl rfl (nestedTrigBase_scaled_cont .sin "d" (by decide)) (by decide)

theorem rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAbsoluteBase_instance :
    NestedAffineTrigExample rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingAbsoluteBase (Real.pi / 4) :=
  nestedAffineTrigExample _ .sin _ rfl rfl (by rw [Real.sin_pi_div_four]; positivity)
    (by rw [Real.cos_pi_div_four]; positivity) (by
      change 0 < 3 + Real.sin (Real.pi / 4)
      rw [Real.sin_pi_div_four]
      positivity)

/-- The residual uses an absolute base and retains the original affine power. -/
def rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAbsoluteBase : CalculusRule :=
  trailingNestedRealPowerReduction rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewriting
    (.app2 .mul (.var "d") (nestedTrigBase (TrigMonomial.cos).op)) "c" "p" "n" (nestedAffineTrigWeight .cos)

theorem rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAbsoluteBase_holds_real :
    rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  trailingNestedRealPowerReduction_holds _ _ _ _ _ _ (by decide) (by decide) (by decide)
    rfl rfl rfl (nestedTrigBase_scaled_cont .cos "d" (by decide)) (by decide)

theorem rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAbsoluteBase_instance :
    NestedAffineTrigExample rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingAbsoluteBase (Real.pi / 4) :=
  nestedAffineTrigExample _ .cos _ rfl rfl (by rw [Real.sin_pi_div_four]; positivity)
    (by rw [Real.cos_pi_div_four]; positivity) (by
      change 0 < 3 + Real.cos (Real.pi / 4)
      rw [Real.cos_pi_div_four]
      positivity)

end OSR.Rubi
