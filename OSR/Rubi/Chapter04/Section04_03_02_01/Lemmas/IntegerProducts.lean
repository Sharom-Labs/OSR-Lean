module

public import OSR.Interp
import OSR.Core.FractionalEntry
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import OSR.Toolkit.Tangent

@[expose] public section
noncomputable section

/-! # Section 4.3.2.1: the complex numbers `2 * 2` and `-(2 * 2)` are integers. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_03_02_01.exists_intValue_two_mul_two : ∃ n, intValue? (2 * 2 : ℂ) = some n := Toolkit.exists_intValue_of_eq_intCast _ 4 (by norm_num)

theorem Section04_03_02_01.exists_intValue_neg_two_mul_two : ∃ n, intValue? (-(2 * 2) : ℂ) = some n := Toolkit.exists_intValue_of_eq_intCast _ (-4) (by norm_num)

end

end OSR.Rubi
