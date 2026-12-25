module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To114AndUnreleasedRules092To099AndVersion4_16Rules007To042
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_02_03.Lemmas
import OSR.Toolkit.General
import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.3 #95 fails over `ℝ` at `a = -1/16` and `d = -1/4`, with `1` for every other parameter:
  the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_not_holds_real : ¬rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := by
  intro h
  have r1 : FieldInterpretation.real.root 1 2 = 1 := Section01_02_02_03.real_root_eq_of_eq_sq (by norm_num) (by norm_num)
  have r2 : FieldInterpretation.real.root (1 / 16) 2 = 1 / 4 := Section01_02_02_03.real_root_eq_of_eq_sq (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion h
    (by simp [rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, List.lookup])
    (fun s => if s = "a" then -1 / 16 else if s = "d" then -1 / 4 else 1)
    (by simp [rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, RealCounterexample.real_lt]; norm_num)
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := Section01_02_02_03.sq_and_fourth_power_bounds h1 h2
      have h3 : 0 < -1 / 16 + v ^ 4 := by linarith
      have h4 : 0 < -1 / 4 + v ^ 2 := by linarith
      simp [rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, DefinedWithPowers, evalWithPowers, Toolkit.real_pow_four, RealCounterexample.real_rootDefined_iff, RealCounterexample.real_pow_two_and_pow_neg_one_and_pow_one,
        h3.le, h0.ne']
      simp [RealCounterexample.real_root_ne_zero h3, h4.ne'])
  simp [rubi01_02_02_03UnreleasedRule095OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, RealCounterexample.real_rootDefined_iff,
    RealCounterexample.real_powDefined_iff] at hΦ
  norm_num [r1, r2] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #93: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real : rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions
    rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.result
      rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => Section01_02_02_03.sqrt_factors_mul_eq_sqrt_quartic_binomial hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.2.3 #94, with 2 c d - e (b - √(b^2 - 4 a c)) ≠ 0. -/
def rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ge (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int 0)]
  priority := 202408
  description := "RUBI 1.2.2.3 #94"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:94" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#94"

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Hg1, Hg2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  refine ⟨⟨⟨H8, hn1⟩, (L.root_of_pos _ Hg1).1, H8, H9⟩, ⟨⟨(L.root_of_pos _ Hg1).1, H7⟩,
      (L.root_of_pos _ Hg1).1, H7⟩, ?_⟩
  have hn3 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn4 : d + e * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize eD1 : 2 * c * d + -1 * e * (b + -1 * X1) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
