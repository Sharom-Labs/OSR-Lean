module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LogarithmParts

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- When the coefficient of `ln x` vanishes, omit that logarithm instead of evaluating it. -/
def rubi03_03Rule004LinearInLogOfLinearOverXReductionWithVanishingConstantTerm : CalculusRule :=
  { rubi03_03Rule004LinearInLogOfLinearOverXReduction with
    id := "integration.rubi03_03Rule004LinearInLogOfLinearOverXReductionWithVanishingConstantTerm"
    result := .app2 .mul (.var "b") (.var "I1")
    offCutComplex := []
    conditions := [.gt (.app2 .mul (.var "c") (.var "d")) (.int 0),
      .eq (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "d"))))) (.int 0)] }

def rubi03_03Rule004LinearInLogOfLinearOverXReductionWithVanishingConstantTerm.heads : List HeadSemantics := []

theorem rubi03_03Rule004LinearInLogOfLinearOverXReductionWithVanishingConstantTerm_holds_complex :
    rubi03_03Rule004LinearInLogOfLinearOverXReductionWithVanishingConstantTerm.HoldsForAllExponentsWithHeads
      rubi03_03Rule004LinearInLogOfLinearOverXReductionWithVanishingConstantTerm.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi03_03Rule004LinearInLogOfLinearOverXReductionWithVanishingConstantTerm,
      rubi03_03Rule004LinearInLogOfLinearOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨hpos, -, hcancel⟩ := hcs
    have hcd : c * d ≠ 0 := by
      rintro h0
      rw [h0] at hpos
      exact absurd hpos.2.2 (lt_irrefl _)
    have hd := right_ne_zero_of_mul hcd
    have h2 (v : ℂ) : c * (d + e * v) = c * d * (1 + e * v * d⁻¹) := by field_simp
    have h3 (v : ℂ) (hv : c * (d + e * v) ≠ 0) : 1 + e * v * d⁻¹ ≠ 0 := by
      rw [h2] at hv
      exact right_ne_zero_of_mul hv
    refine ⟨hF.mono fun v w => ⟨⟨.inl hd, h3 v w.1⟩, w.2⟩,
      fun Φ hΦ => (hΦ.const_mul b).congr_deriv ?_⟩
    rw [h2, ln_pos_mul_complex E _ _ hpos (h3 _ hF.self_of_nhds.1)]
    linear_combination -t⁻¹ * hcancel⟩

end OSR.Rubi
