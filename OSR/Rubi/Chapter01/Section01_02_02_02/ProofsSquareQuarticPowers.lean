module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRule017AndVersion4_16Rule006
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Real powers of the square quartic

On `b² = 4ac`, the residual power has the absolute base `|b/2 + c x²|`.
The constant multiplier carries the sign of `c`; neither the exponent test
nor the auxiliary integer part is needed.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem scaled_square_real_power {c z p : ℝ} (hc : c ≠ 0)
    (h : RealPowerIsDefined (c⁻¹ * z ^ 2) p) :
    RealPowerIsDefined c⁻¹ p ∧ RealPowerIsDefined |z| (2 * p) ∧
      (c⁻¹ * z ^ 2) ^ p = c⁻¹ ^ p * |z| ^ (2 * p) := by
  have hz := (pow_ne_zero_iff (by decide : 2 ≠ 0)).1 (right_ne_zero_of_mul h.ne_zero)
  have eh : (z ^ 2) ^ p = |z| ^ (2 * p) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  refine ⟨?_, .inl (abs_pos.2 hz), ?_⟩
  · rcases h with hp | ⟨-, j, hj⟩
    · exact .inl (pos_of_mul_pos_left hp (sq_nonneg z))
    · exact .inr ⟨inv_ne_zero hc, j, hj⟩
  · rcases h with hp | ⟨-, j, rfl⟩
    · rw [Real.mul_rpow (pos_of_mul_pos_left hp (sq_nonneg z)).le (sq_nonneg _), eh]
    · rw [← eh, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

private theorem square_quartic_identity {a b c x : ℝ} (hc : c ≠ 0) (h : b ^ 2 + -4 * a * c = 0) :
    a + b * x ^ 2 + c * x ^ 4 = c⁻¹ * (b * 2⁻¹ + c * x ^ 2) ^ 2 := by
  field_simp
  linear_combination -h

/-- RUBI 1.2.2.2 #6, with the absolute square factor for arbitrary real exponents. -/
def rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare : CalculusRule :=
  { rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0), .ne (.var "c") (.int 0)]
    result := .app2 .mul (.pow (.pow (.var "c") (.int (-1))) (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
      (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.app2 .mul (.int 2) (.var "p"))))]
    description := "RUBI 1.2.2.2 #6, absolute square factor" }

def rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare_holds_real :
    rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare.HoldsForAllExponentsWithHeads
      rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc _ _ =>
    ⟨(env "c")⁻¹ ^ env "p", .of_forall fun x h => ?_⟩
  simp only [rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare,
    rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting] at hc h ⊢
  read_rule at hc h ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, realWithHeads_pow, pow_defined_iff_real,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, zpow_neg_one] at h ⊢
  have hq := square_quartic_identity hc.2 hc.1 (x := x)
  rw [hq] at h ⊢
  obtain ⟨ha, hb, he⟩ := scaled_square_real_power hc.2 h.2
  refine ⟨⟨h.1, hb⟩, ⟨hc.2, ha⟩, ?_⟩
  rw [he]
  ring

private noncomputable def absoluteSquareSample : String → ℝ
  | "a" => 4
  | "b" => -4
  | "m" => 0
  | "p" => 1 / 4
  | _ => 1

/-- At `x=1` the quartic is 1 but its unsquared factor is -1. With `p=1/4`
the printed residual takes the square root of that negative number. -/
private theorem absolute_square_quartic_applies_real :
    let I := FieldInterpretation.real.withHeadInterpretation (HeadInterpretation.none (α := ℝ))
    let P := PowerExtension.realWithHeads (HeadInterpretation.none (α := ℝ))
    let env := absoluteSquareSample
    let r := rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      ¬ DefinedWithPowers I P env rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.integrals.head!.2 := by
  have hh : ¬ ∃ j : ℤ, (1 / 2 : ℝ) = j := by
    rintro ⟨j, hj⟩
    have h₁ : (0 : ℝ) < (j : ℝ) := by linarith
    have h₂ : (j : ℝ) < 1 := by linarith
    exact (not_lt_of_ge (Int.add_one_le_of_lt (show 0 < j by exact_mod_cast h₁))) (by exact_mod_cast h₂)
  simp only [rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingAbsoluteSquare,
    rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [absoluteSquareSample, realWithHeads_pow, pow_defined_iff_real, RealPowerIsDefined, hh]

end OSR.Rubi
