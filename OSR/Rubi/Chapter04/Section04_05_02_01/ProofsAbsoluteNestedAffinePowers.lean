module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules001To048
public import OSR.Toolkit.RealNestedAffinePower
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Flatten nested trigonometric powers while retaining the affine weight. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower

/-- The residual uses an absolute base and retains the original affine power. -/
def rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewritingAbsoluteBase : CalculusRule :=
  trailingNestedRealPowerReduction rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting
    (.app2 .mul (.var "d") (nestedTrigBase (TrigMonomial.sec).op)) "c" "p" "n" (nestedAffineTrigWeight .sec)

theorem rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewritingAbsoluteBase_holds_real :
    rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  trailingNestedRealPowerReduction_holds _ _ _ _ _ _ (by decide) (by decide) (by decide)
    rfl rfl rfl (nestedTrigBase_scaled_cont .sec "d" (by decide)) (by decide)

theorem rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewritingAbsoluteBase_instance :
    NestedAffineTrigExample rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewritingAbsoluteBase (Real.pi / 4) :=
  nestedAffineTrigExample _ .sec _ rfl rfl (by rw [Real.sin_pi_div_four]; positivity)
    (by rw [Real.cos_pi_div_four]; positivity) (by
      change 0 < 3 + FieldInterpretation.real.fn .sec (Real.pi / 4)
      rw [TrigAndExpLaws.real.sec_eq]
      change 0 < 3 + (Real.cos (Real.pi/4))⁻¹
      rw [Real.cos_pi_div_four]
      positivity)

end OSR.Rubi
