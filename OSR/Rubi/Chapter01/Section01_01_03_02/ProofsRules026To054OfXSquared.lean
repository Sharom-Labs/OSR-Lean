module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_03_02.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.NonintegerFractions
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.3.2 #36 fails over `ℝ` at `a = 1`, `b = -1`, `x = 0`: the integrand `x² / (1 - x⁴)^(1/4)`
is defined near `0`, and the integrand `(x² (1 - x⁴)^(1/4))⁻¹` of its integral is not defined
  at `0`. -/
theorem rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction_not_holds_real : ¬rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction.HoldsForAllExponents .real := by
  intro h
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction.conditions rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction.body
      rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction.result rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction.integrals at h
  have h' := h (fun s => if s = "a" then 1 else if s = "b" then -1 else 0) ?_ 0 ?_
  · simp [rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at h'
    simp only [PowerDerivativeLaws.real.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_rpow_four] at h'
    have h0 := h'.1.2.self_of_nhds
    norm_num at h0
  · simp [rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    simp only [PowerDerivativeLaws.real.pow_neg_one]
    show -(1 : ℝ)⁻¹ < 0
    norm_num
  · simp [rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction, DefinedWithPowers, evalWithPowers]
    simp only [PowerDerivativeLaws.real.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_rpow_four]
    exact ⟨Section01_01_03_02.eventually_one_sub_pow_four_pos_near_zero.mono fun x hx => Or.inr (Or.inl hx),
      Section01_01_03_02.eventually_one_sub_pow_four_pos_near_zero.mono fun x hx => Or.inl (Real.rpow_pos_of_pos hx _).ne'⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #35: raising `4⁻¹` by 1. -/
theorem rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction.conditions
      rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction.body rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction.result
      rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_one_quarter I, Toolkit.not_exists_toInt_five_quarters I, false_or] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) 4⁻¹ = 0 ∨ P.powDefined
    (2 * P.pow (a + b * x ^ 4) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_pow 3).fun_mul (((K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 4) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul
    _).const_add _)).const_mul _).fun_inv (by grind))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 4) (5 * 4⁻¹) = P.pow (a + b * t ^ 4) (4⁻¹) * (a + b * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 4) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_real : rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_complex : rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `5 / 4` is not an integer. -/
theorem Section01_01_03_02.not_int_five_fourths : ¬∃ k : ℤ, (5 : ℝ) * 4⁻¹ = k := by
  rintro ⟨k, hk⟩
  have h1 : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < k by rw [← hk]; norm_num)
  have h2 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by rw [← hk]; norm_num)
  omega

/-- 1.1.3.2 #23: raising `m` by 4. -/
theorem rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction.conditions rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction.body rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction.result
      rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction.integrals := by
  intro env hcs t hF
  have e4 : ∀ x : 𝕜, P.pow x 4 = x ^ 4 := fun x => by simpa using K.pow_int x 4
  have ni : ∀ k : ℤ, (5 * 4⁻¹ : 𝕜) ≠ k := fun k h => by
    have h1 : ((4 * k : ℤ) : 𝕜) = ((5 : ℤ) : 𝕜) := by
      push_cast
      rw [← h]
      field_simp
    have h2 : 4 * k = 5 := by exact_mod_cast h1
    omega
  simp [rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m at *
  simp only [K.pow_neg_one, e4] at *
  obtain ⟨hm, ha⟩ := hcs
  obtain ⟨hX, hQ, -⟩ := hF
  replace hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hQ.mono fun x h => h.resolve_left fun ⟨k, hk, _⟩ => ni k hk
  have hR : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) 4⁻¹ :=
    hQ.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; field_simp; norm_num)
  have hX0 := hX.self_of_nhds
  have ht0 := K.ne_zero _ _ hX0
  have hR0 := hR.self_of_nhds
  have hq := K.ne_zero _ _ hR0
  have hr := A.ne_zero _ _ hR0
  refine ⟨⟨hX.mono fun x h => K.defined_of_eq_add_int 4 h (by push_cast; ring), hQ.mono fun x h => .inr h,
    hQ.mono fun x h => .inl (A.ne_zero _ _ h)⟩, fun Φ hΦ =>
    ⟨⟨⟨hX.mono fun x h => K.defined_add_one h, hR.mono fun x h => .inr h,
      hR.mono fun x h => .inl ⟨⟨ha, hm⟩, A.ne_zero _ _ h⟩⟩, .inl ⟨ha, hm⟩⟩, ?_⟩⟩
  have dX := K.hasDerivAt_pow_div (K.defined_add_one hX0)
  have dQ := K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 4) hR0
    (((hasDerivAt_pow 4 t).const_mul b).const_add a)
  refine ((dX.fun_mul ((dQ.const_mul (a * (m + 1))).fun_inv
    (mul_ne_zero (mul_ne_zero ha hm) hr))).fun_add
      (hΦ.const_mul (b * m * (a * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
  rw [K.pow_eq_pow_mul_zpow 1 hq (show (5 * 4⁻¹ : 𝕜) = 4⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; field_simp; norm_num),
    K.pow_eq_pow_mul_zpow 4 ht0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one m ht0]
  have e5 : t ^ (4 : ℤ) = t ^ 4 := by norm_cast
  rw [zpow_one, e5]
  generalize P.pow (a + b * t ^ 4) 4⁻¹ = R at *
  generalize P.pow t m = T at *
  clear hX hQ hR hX0 hR0 hΦ dX dQ ni e4 e5
  push_cast
  generalize hz : a + b * t ^ 4 = z at *
  field_simp
  subst hz
  ring

theorem rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_real : rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_complex : rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion.conditions rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion.body rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion.result rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩, ⟨⟨⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (b * a⁻¹) 2 = r at *
  generalize I.root (a + b * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion_holds_real : rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion_holds_off_all_cuts : rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_01_03_02Rule047XSquaredOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion.conditions rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion.body rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion.result rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩, ⟨⟨⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  generalize I.root (a + b * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion_holds_real : rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion_holds_off_all_cuts : rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_01_03_02Rule049XSquaredOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.1.3.2 #32, with a > 0, b > 0. -/
def rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 201061
  description := "RUBI 1.1.3.2 #32"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#32"

theorem rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate.conditions rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate.body rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate.result rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, Hg1, Hg2⟩ := hc
  have hn1 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
        * x ^ 2) * h + -x ^ 3
        * L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg2) 3 (by norm_num) + -1 * L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg1) 3 (by norm_num))
  have hn2 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ + P.pow b 3⁻¹ * x) * h + -x ^ 3
        * L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg2) 3 (by norm_num) + -1 * L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg1) 3 (by norm_num))
  have hn4 : P.pow a 3⁻¹ ^ 2 + -1 * P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨Or.inr (L.powDefined_of_pos Hg1), Or.inr (L.powDefined_of_pos Hg2)⟩, hn2⟩,
      ⟨Or.inr (L.powDefined_of_pos Hg1), Or.inr (L.powDefined_of_pos Hg2)⟩, ⟨⟨Or.inr (L.powDefined_of_pos Hg1),
      Or.inr (L.powDefined_of_pos Hg1), Or.inr (L.powDefined_of_pos Hg2)⟩, Or.inr (L.powDefined_of_pos Hg2)⟩, hn4⟩,
      ⟨⟨⟨Or.inr (L.powDefined_of_pos Hg1), Or.inr (L.powDefined_of_pos Hg2)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne (L.powDefined_of_pos Hg1)))) ((L.pow_ne (L.powDefined_of_pos Hg2)))⟩, ⟨Or.inr (L.powDefined_of_pos Hg1), Or.inr (L.powDefined_of_pos Hg2)⟩, mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne (L.powDefined_of_pos Hg1)))) ((L.pow_ne (L.powDefined_of_pos Hg2)))⟩, ?_⟩
  have hx1 : P.pow a 3⁻¹ ≠ 0 := (L.pow_ne (L.powDefined_of_pos Hg1))
  have hx2 : P.pow b 3⁻¹ ≠ 0 := (L.pow_ne (L.powDefined_of_pos Hg2))
  have hs1 := L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg1) 3 (by norm_num)
  have hs2 := L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg2) 3 (by norm_num)
  generalize P.pow a 3⁻¹ = X1 at *
  generalize P.pow b 3⁻¹ = X2 at *
  obtain rfl : a = X1 ^ 3 := by linear_combination -hs1
  obtain rfl : b = X2 ^ 3 := by linear_combination -hs2
  generalize eD1 : X1 + X2 * x = D1 at *
  generalize eD2 : X1 ^ 2 + -1 * X1 * X2 * x + X2 ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : (X1 ^ 3) + (X2 ^ 3) * x ^ 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate_holds_real : rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule032XOverCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.1.3.2 #34, with b a^(-1) > 0. -/
def rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201078
  description := "RUBI 1.1.3.2 #34"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#34"

theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate.conditions rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate.body rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate.result rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, Hg1⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, Or.inr (L.powDefined_of_pos Hg1)⟩, H4, H5⟩, ⟨H1, Or.inr (L.powDefined_of_pos Hg1)⟩, H4, H5⟩,
      ⟨⟨⟨H1, Or.inr (L.powDefined_of_pos Hg1)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (L.powDefined_of_pos Hg1)))⟩, ⟨H1, Or.inr (L.powDefined_of_pos Hg1)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (L.powDefined_of_pos Hg1)))⟩, ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (L.powDefined_of_pos Hg1))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate_holds_real : rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
