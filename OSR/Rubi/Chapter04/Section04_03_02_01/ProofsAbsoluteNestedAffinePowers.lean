module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules020To060
public import OSR.Toolkit.RealNestedAffinePower
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Flatten nested trigonometric powers while retaining the affine weight. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower

/-- The residual uses an absolute base and retains the original affine power. -/
def rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAbsoluteBase : CalculusRule :=
  trailingNestedRealPowerReduction rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting
    (.app2 .mul (.var "d") (nestedTrigBase (TrigMonomial.tan).op)) "c" "p" "n" (nestedAffineTrigWeight .tan)

theorem rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAbsoluteBase_holds_real :
    rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  trailingNestedRealPowerReduction_holds _ _ _ _ _ _ (by decide) (by decide) (by decide)
    rfl rfl rfl (nestedTrigBase_scaled_cont .tan "d" (by decide)) (by decide)

theorem rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAbsoluteBase_instance :
    NestedAffineTrigExample rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingAbsoluteBase (Real.pi / 4) :=
  nestedAffineTrigExample _ .tan _ rfl rfl (by rw [Real.sin_pi_div_four]; positivity)
    (by rw [Real.cos_pi_div_four]; positivity) (by
      change 0 < 3 + Real.tan (Real.pi / 4)
      rw [Real.tan_pi_div_four]
      positivity)

/-- The residual uses an absolute base and retains the original affine power. -/
def rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingAbsoluteBase : CalculusRule :=
  trailingNestedRealPowerReduction rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting
    (.app2 .mul (.var "d") (nestedTrigBase (TrigMonomial.cot).op)) "c" "p" "n" (nestedAffineTrigWeight .cot)

theorem rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingAbsoluteBase_holds_real :
    rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingAbsoluteBase.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  trailingNestedRealPowerReduction_holds _ _ _ _ _ _ (by decide) (by decide) (by decide)
    rfl rfl rfl (nestedTrigBase_scaled_cont .cot "d" (by decide)) (by decide)

theorem rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingAbsoluteBase_instance :
    NestedAffineTrigExample rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingAbsoluteBase (Real.pi / 4) :=
  nestedAffineTrigExample _ .cot _ rfl rfl (by rw [Real.sin_pi_div_four]; positivity)
    (by rw [Real.cos_pi_div_four]; positivity) (by
      change 0 < 3 + FieldInterpretation.real.fn .cot (Real.pi / 4)
      rw [TrigAndExpLaws.real.cot_eq]
      change 0 < 3 + Real.cos (Real.pi/4) * (Real.sin (Real.pi/4))⁻¹
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      positivity)

end OSR.Rubi
