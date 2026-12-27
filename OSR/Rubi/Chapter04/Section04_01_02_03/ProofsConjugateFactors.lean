module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRule014OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules008To013WithPowersOfSinAndLinearInSinByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules015To021WithPowersOfSinAndLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules022To024WithPowersOfSinAndLinearInSin -- shake: keep (proof discovery)
import OSR.Toolkit.ConjugateRadicands
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Rubi section 4.1.2.3: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting.conditions rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting.body rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting.result rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting, Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression, variableExpression, integerExpression] at hc hF ⊢
  slope_values [rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h3, h2, h4⟩ := hc
  have h1 : b * c + a * d = 0 := (mul_eq_zero.1 (show (b * c + -1 * a * d) * (b * c + a * d) = 0 by
    linear_combination d ^ 2 * -1 * h2 + b ^ 2 * h4)).resolve_left h3
  obtain ⟨⟨hA, hC⟩, h0⟩ := hF
  obtain ⟨h5, C0⟩ := mul_ne_zero_iff.1 h0
  obtain ⟨s0, A0⟩ := mul_ne_zero_iff.1 h5
  have q := L.fn.sq (e + f * x)
  have rA := L.ne_zero_of_root_ne_zero hA A0
  have rC := L.ne_zero_of_root_ne_zero hC C0
  obtain ⟨c0, -, -⟩ := conjugate_sine_radicands h1 h2 q rA rC
  refine ⟨mul_ne_zero c0 s0, ⟨c0, ⟨rA, hA⟩, rC, hC⟩, conjugate_sine_logarithmic_slope_eq_zero h1 h2 q rA rC, ?_⟩
  field_simp

theorem rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting_holds_complex : rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule019OneOverProductOfSinAndTwoSqrtsOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
