module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules107To126WithSqrtOfQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.LinearCombinationNear
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowerHalfShift
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Linear powers beside quadratic roots, without half-integer selection tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem quadratic_ne_zero_at_nonzero_point [CharZero 𝕜]
    (L : InterpretationLawsNearPoint I P) {a b x : 𝕜} (hx : x ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, I.rootDefined (a + b * y ^ 2) 2) : a + b * x ^ 2 ≠ 0 := by
  by_cases hb : b = 0
  · simpa [hb] using hab.resolve_right (not_not_intro hb)
  have hd : HasStrictDerivAt (fun y => a + b * y ^ 2) (b * (2 * x)) x := by
    simpa [add_comm] using (((hasStrictDerivAt_pow 2 x).const_mul b).const_add a)
  exact L.radicand _ _ x hd h (fun _ => mul_ne_zero hb (mul_ne_zero two_ne_zero hx))

/-- `rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers` without the condition that `c` is off the cut for `d = 0`; with principal values it doesn't hold. -/
def rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut : CalculusRule := { rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion with
  id := "integration.rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:176"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.pow (.int 2) (.int (-1))))),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0))] }

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.conditions rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.body rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.result rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, zpow_neg_one, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Bool.and_false, Bool.true_and, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hn, hc, hab⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp2 : P.powDefined c (n + 1 * 2⁻¹) := by
    have he : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by
      simpa using L.pow.pow_int (2 : 𝕜) (-1)
    simpa only [one_mul, ← he] using hc.2
  obtain ⟨hr1, hR, hs, hv⟩ := linear_power_half_shift L.toInterpretationLaws H hn (.inl hp2) H6
  rw [hv]
  have hr2 := quadratic_ne_zero_at_nonzero_point L H8 hab
    (hN.mono fun _ hy => hy.1.2)
  have hp3 := hs
  have hn1 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) ((L.root_ne_zero H7 hr2))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  have hn2 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn1⟩, ⟨⟨hr1, H7⟩, hn2⟩, ⟨⟨hp2, hp3⟩, hp3⟩, H8⟩, hp2, ?_⟩
  have hx3 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hx4 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (c + d * x) 2 = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow c (n + 1 * 2⁻¹) = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

def rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_real :
    rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
      root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_complex :
    rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
      root_defined_of_pow_defined_of_not_int_complex⟩

/-- `rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers` without the condition that `c` is off the cut for `d = 0`; with principal values it doesn't hold. -/
def rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut : CalculusRule := { rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion with
  id := "integration.rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:177"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.pow (.int 2) (.int (-1))))),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0))] }

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.conditions rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.body rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.result rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, zpow_neg_one, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hn, hc, hab⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp2 : P.powDefined c (n + 1 * 2⁻¹) := by
    have he : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by
      simpa using L.pow.pow_int (2 : 𝕜) (-1)
    simpa only [one_mul, ← he] using hc.2
  obtain ⟨hr1, hR, hs, hv⟩ := linear_power_half_shift L.toInterpretationLaws H hn (.inl hp2) H6
  obtain ⟨hp, hInv⟩ := L.toInterpretationLaws.pow_neg_eq_inv_pow hs
    (e := -1 * n + -1 * 1 * 2⁻¹) (by ring)
  have hS := L.toInterpretationLaws.alg.ne_zero _ _ hs
  rw [hv] at hS
  have hW := L.toInterpretationLaws.alg.ne_zero _ _ H6
  rw [hInv, hv]
  have hr2 := quadratic_ne_zero_at_nonzero_point L H8 hab
    (hN.mono fun _ hy => hy.1.2)
  have hp3 := hp
  have hn1 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H8) ((L.root_ne_zero H7 hr2))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn1⟩, ⟨H6, H7, (L.root_ne_zero H7 hr2)⟩, ⟨hp2, hp3⟩, H8⟩, hp2, ?_⟩
  have hx3 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hx4 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx5 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H7
  generalize I.root (c + d * x) 2 = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow c (n + 1 * 2⁻¹) = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

def rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_real :
    rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
      root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_complex :
    rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
      root_defined_of_pow_defined_of_not_int_complex⟩

/-- `rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers` without the condition that `c` is off the cut for `d = 0`; with principal values it doesn't hold. -/
def rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut : CalculusRule := { rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion with
  id := "integration.rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:184"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.pow (.int 2) (.int (-1)))))] }

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.conditions rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.body rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.result rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, zpow_neg_one, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Bool.and_false, Bool.true_and, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hn, hc⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp2 : P.powDefined c (n + 1 * 2⁻¹) := by
    have he : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by
      simpa using L.pow.pow_int (2 : 𝕜) (-1)
    simpa only [one_mul, ← he] using hc.2
  obtain ⟨hr1, hR, hs, hv⟩ := linear_power_half_shift L H hn (.inl hp2) H6
  rw [hv]
  have hp3 := hs
  have hn1 : x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  have hn2 : I.root (a + b * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination x * h)
  have hn3 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  have hn4 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (hn2) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn3⟩, ⟨⟨hr1, H7⟩, hn4⟩, ⟨hp2, hp3⟩, hn1⟩, hp2, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow c (n + 1 * 2⁻¹) = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

def rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_real :
    rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.realWithHeads E)
      root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_complex :
    rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.complexWithHeads E)
      root_defined_of_pow_defined_of_not_int_complex⟩

/-- `rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers` without the condition that `c` is off the cut for `d = 0`; with principal values it doesn't hold. -/
def rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut : CalculusRule := { rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion with
  id := "integration.rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:185"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.pow (.int 2) (.int (-1)))))] }

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.conditions rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.body rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.result rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, zpow_neg_one, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hn, hc⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp2 : P.powDefined c (n + 1 * 2⁻¹) := by
    have he : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by
      simpa using L.pow.pow_int (2 : 𝕜) (-1)
    simpa only [one_mul, ← he] using hc.2
  obtain ⟨hr1, hR, hs, hv⟩ := linear_power_half_shift L H hn (.inl hp2) H6
  obtain ⟨hp, hInv⟩ := L.pow_neg_eq_inv_pow hs
    (e := -1 * n + -1 * 1 * 2⁻¹) (by ring)
  have hS := L.alg.ne_zero _ _ hs
  rw [hv] at hS
  have hW := L.alg.ne_zero _ _ H6
  rw [hInv, hv]
  have hp3 := hp
  have hn1 : x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  have hn2 : I.root (a + b * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination x * h)
  have hn3 : x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show x * I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = x * I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨⟨hr1, H7⟩, hn3⟩, ⟨H6, H7, hn2⟩, ⟨hp2, hp3⟩, hn1⟩, hp2, ?_⟩
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow c (n + 1 * 2⁻¹) = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

def rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_real :
    rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.realWithHeads E)
      root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_complex :
    rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.complexWithHeads E)
      root_defined_of_pow_defined_of_not_int_complex⟩

/-- For `d = 0` the root of `c + d x` in the new integral has no value at a `c` on the cut. -/
def rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers : CalculusRule := { rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut with
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:176"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.pow (.int 2) (.int (-1))))),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)),
    .or (.ne (.var "d") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers_holds_real :
    rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) root_defined_of_pow_defined_of_not_int_real).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

theorem rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers_holds_off_all_cuts :
    rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

/-- For `d = 0` the root of `c + d x` in the new integral has no value at a `c` on the cut. -/
def rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers : CalculusRule := { rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut with
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:177"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.pow (.int 2) (.int (-1))))),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)),
    .or (.ne (.var "d") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers_holds_real :
    rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) root_defined_of_pow_defined_of_not_int_real).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

theorem rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers_holds_off_all_cuts :
    rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

/-- For `d = 0` the root of `c + d x` in the new integral has no value at a `c` on the cut. -/
def rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers : CalculusRule := { rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut with
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:184"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.pow (.int 2) (.int (-1))))),
    .or (.ne (.var "d") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers_holds_real :
    rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

theorem rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers_holds_off_all_cuts :
    rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

/-- For `d = 0` the root of `c + d x` in the new integral has no value at a `c` on the cut. -/
def rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers : CalculusRule := { rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut with
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:185"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.pow (.int 2) (.int (-1))))),
    .or (.ne (.var "d") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers_holds_real :
    rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

theorem rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers_holds_off_all_cuts :
    rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

end OSR.Rubi
