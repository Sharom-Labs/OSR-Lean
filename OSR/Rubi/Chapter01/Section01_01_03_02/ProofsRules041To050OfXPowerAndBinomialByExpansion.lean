module

public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.conditions rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.body rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.result rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, -, H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  exact ⟨H3, H4, H5⟩

theorem rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.heads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.heads], fun E _ => rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.heads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated.heads], fun E _ => rubi01_01_03_02Rule044XPowerOverBinomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule041XPowerOverBinomialExpansion.conditions rubi01_01_03_02Rule041XPowerOverBinomialExpansion.body rubi01_01_03_02Rule041XPowerOverBinomialExpansion.result rubi01_01_03_02Rule041XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule041XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k, hk⟩, -, ⟨j, rfl⟩, -, -, ⟨⟨-, hab⟩, hrt⟩, ⟨hs, hs0⟩, ha, hb, -⟩ := hc
  have hab0 : a * b⁻¹ ≠ 0 := fun h =>
    hrt (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ hab, h]))
  obtain ⟨h0, h1, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.root_pow _ 4⁻¹ hab hab0
  have h4 := L.root_power_pow_eq_self h3 4 (by norm_num)
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := n * 4⁻¹) k hx hk rfl
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := n * 2⁻¹) (r := (x ^ k) ^ (2 : ℕ)) (k * 2) hx
    (by push_cast; linear_combination 2 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)
  have p4 := L.pow_eq_of_zpow_eq (v := x) (e := n) (r := (x ^ k) ^ 4) (k * 4) hx
    (by push_cast; linear_combination 4 * hk) (by rw [zpow_mul]; exact_mod_cast rfl)
  have h5 := L.rootDefined_ofNat 2
  have h6 := L.root_sq _ h5
  have h7 := L.pow_ne h3
  have hq := L.root_ne_zero h5 two_ne_zero
  have hy := zpow_ne_zero k hx
  have h8 : a = b * P.pow (a * b⁻¹) 4⁻¹ ^ 4 := by rw [h4]; field_simp
  have p5 := L.pow_eq_of_zpow_eq (v := x) (e := (j : 𝕜) + -1 * n * 4⁻¹) (r := x ^ j * (x ^ k)⁻¹) (j - k) hx
    (by push_cast; linear_combination -hk) (by rw [zpow_sub₀ hx, div_eq_mul_inv])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := (j : 𝕜)) j hx rfl rfl
  rw [p4.2] at h2
  rw [p1.2, p2.2, p4.2, p5.2, p6.2]
  generalize I.ext.fn "s" [a, b] = s at *
  generalize P.pow (a * b⁻¹) 4⁻¹ = r at *
  generalize I.root 2 2 = q at *
  generalize x ^ k = y at *
  have key : ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b = s ^ 4 * (a + b * y ^ 4) := by
    linear_combination -b * (s * r) ^ 2 * (s * y) ^ 2 * h6 - s ^ 4 * h8
  have h9 := left_ne_zero_of_mul (key ▸ mul_ne_zero (pow_ne_zero 4 hs0) h2)
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 h9
  have hd := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq) hb) (mul_ne_zero hs0 h7)
  refine ⟨⟨⟨p5.1, ⟨⟨⟨hs, hb, Or.inr h3⟩, ⟨⟨h5, hs, hb, Or.inr h3⟩, hs⟩, p1.1⟩, hs, p2.1⟩, h10⟩,
    p5.1, ⟨⟨⟨hs, hb, Or.inr h3⟩, ⟨⟨h5, hs, hb, Or.inr h3⟩, hs⟩, p1.1⟩, hs, p2.1⟩, h11⟩,
    ⟨⟨hs, ⟨h5, hs, hb, Or.inr h3⟩, hd⟩, hs, ⟨h5, hs, hb, Or.inr h3⟩, hd⟩, ?_⟩
  have e2 : a + b * y ^ 4 = ((s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2) *
      ((s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2) * b / s ^ 4 := by
    rw [key]; field_simp
  rw [e2]
  generalize eA : (s * r) ^ 2 + -1 * q * (s * r) * s * y + s ^ 2 * y ^ 2 = A at *
  generalize eB : (s * r) ^ 2 + q * (s * r) * s * y + s ^ 2 * y ^ 2 = B at *
  generalize x ^ j = z at *
  field_simp
  subst eA eB
  ring

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule041XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads], fun E _ => rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule041XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule041XPowerOverBinomialExpansion.heads], fun E _ => rubi01_01_03_02Rule041XPowerOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

/-- RUBI 1.1.3.2 #99, with b a^(-1) > 0. -/
def rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 4)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.pow (.var "x") (.int 4)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201077
  description := "RUBI 1.1.3.2 #99"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#99"

/-- The heads `rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads : List HeadSemantics := rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansion.heads

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.conditions rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.body rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.result rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨hs, hs0⟩, ha, -, -, hab⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.powDefined_of_pos (p := 3⁻¹) hab
  have h7 := L.pow_ne h3
  have hd : 2 * (I.ext.fn "s" [b, a] * P.pow (b * a⁻¹) 3⁻¹) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero hs0 h7))
  refine ⟨⟨⟨h1, h2⟩, ⟨⟨L.rootDefined_ofNat 3, hs⟩, hs, ha, Or.inr h3⟩, h1, h2⟩,
    ⟨⟨⟨L.rootDefined_ofNat 3, hs⟩, ⟨hs, ha, Or.inr h3⟩, hd⟩, ⟨hs, ha, Or.inr h3⟩, hd⟩, ?_⟩
  generalize I.ext.fn "s" [b, a] = s at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = r at *
  generalize I.root 3 2 = q at *
  generalize I.root (a + b * x ^ 6) 2 = X at *
  field_simp
  ring


theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansion.heads],
      fun E _ => rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate.heads, rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansion.heads],
      fun E _ => rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionNondegenerate_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
