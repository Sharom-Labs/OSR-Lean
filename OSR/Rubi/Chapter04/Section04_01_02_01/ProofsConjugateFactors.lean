module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule001TwoFactorsOfLinearInSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule009TwoPowersOfLinearInSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule016PowerOfLinearInSinTimesLinearInSinClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule017PowerOfLinearInSinTimesLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule023PowerOfLinearInSinTimesLinearInSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule025SinSquaredTimesPowerOfLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules002To003WithPowersOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules005To008WithPowersOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules010To013WithPowersOfLinearInSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules014To015ByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules020To022OfPowerOfLinearInSinAndLinearInSin -- shake: keep (proof discovery)
import OSR.Toolkit.ConjugateRadicands
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Rubi section 4.1.2.1: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting.conditions rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting.body rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting.result rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting, Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc hF ⊢
  slope_values [rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨⟨hA, hC⟩, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have q := L.fn.sq (e + f * x)
  have rA := L.ne_zero_of_root_ne_zero hA A0
  have rC := L.ne_zero_of_root_ne_zero hC C0
  obtain ⟨c0, -, -⟩ := conjugate_sine_radicands h1 h2 q rA rC
  refine ⟨c0, ⟨c0, ⟨rA, hA⟩, rC, hC⟩, conjugate_sine_logarithmic_slope_eq_zero h1 h2 q rA rC, ?_⟩
  field_simp

theorem rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting_holds_complex : rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
