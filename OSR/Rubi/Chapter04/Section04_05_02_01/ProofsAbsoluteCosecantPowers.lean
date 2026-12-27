module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedLocallyConstantFactor
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.ThreeHalves

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem half_integer_not_integer {m : ℝ} (h : ∃ j : ℤ, m + 2⁻¹ = j) (k : ℤ) : m ≠ k := by
  intro hm
  obtain ⟨j, hj⟩ := h
  apply three_half_ne_int (K := ℝ) (j - k + 1)
  push_cast
  rw [hm] at hj
  linarith

/-- Real half-integral powers of the two transferred bases, without real domain restrictions. -/
def rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewritingAbsoluteValueForm"
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))
      (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "n")))
      (.pow (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
        (.app2 .add (.var "m") (.var "n"))) (.int (-1))))]
    description := "Real cosecant rewriting with absolute values of the transferred bases" }

/-- Instance: `a = d = 2`, `b = c = f = 1`, `e = π/2 − 1`, `x = 1`,
and `m = n = 1/2`. Both original and transferred linear bases are `3`. -/
theorem rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewritingAbsoluteValueForm_holds_real : rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_interpretation_abs_eq, real_abs_defined, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul,
    neg_one_mul, zero_add, add_zero, Expr.closed, Bool.and_false, Bool.false_eq_true, false_and, false_or, forall_true_left] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n at *
  have hs := L.fn.csc_ne _ hF.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  obtain ⟨hm, hn, _, _, _⟩ := hc
  have hA : 0 < a + b * s⁻¹ := hF.1.2.resolve_right fun ⟨_, k, hk⟩ => half_integer_not_integer hm k hk
  have hC : 0 < c + d * s⁻¹ := hF.2.2.resolve_right fun ⟨_, k, hk⟩ => half_integer_not_integer hn k hk
  have hBs : |b + a * s| = (a + b * s⁻¹) * |s| := by
    rw [show b + a * s = (a + b * s⁻¹) * s by field_simp; ring, abs_mul, abs_of_pos hA]
  have hDs : |d + c * s| = (c + d * s⁻¹) * |s| := by
    rw [show d + c * s = (c + d * s⁻¹) * s by field_simp; ring, abs_mul, abs_of_pos hC]
  have hs' := abs_pos.2 hs
  have hsmn : PowerExtension.real.powDefined |s| (m + n) := .inl hs'
  refine ⟨⟨⟨.inl ?_, .inl ?_⟩, hsmn, (Real.rpow_pos_of_pos hs' _).ne'⟩, ?_⟩
  · rw [hBs]; exact mul_pos hA hs'
  · rw [hDs]; exact mul_pos hC hs'
  · change |b + a * s| ^ m * |d + c * s| ^ n * (|s| ^ (m + n))⁻¹ =
      (a + b * s⁻¹) ^ m * (c + d * s⁻¹) ^ n
    rw [hBs, hDs, Real.mul_rpow hA.le hs'.le, Real.mul_rpow hC.le hs'.le, Real.rpow_add hs']
    have h1 := (Real.rpow_pos_of_pos hs' m).ne'
    have h2 := (Real.rpow_pos_of_pos hs' n).ne'
    field_simp

end OSR.Rubi
