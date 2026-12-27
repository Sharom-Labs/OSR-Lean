module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.conditions rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.body rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.result rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc0, hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have hs1 := L.root_sq _ hr
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize hqv : I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hf : (b + -1 * q + 2 * c * x) * (b + q + 2 * c * x) = 4 * c * (a + b * x + c * x ^ 2) := by
    linear_combination -hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) hc0) hp)
  have hd1 := mul_ne_zero hf1 hs
  have hd2 := mul_ne_zero hf2 hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + -1 * q + 2 * c * x) *
      (b + q + 2 * c * x)) := by
    rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 h1 h2 hp hd1 hd2 hqv hr
  generalize e1 : b + -1 * q + 2 * c * x = D1 at *
  generalize e2 : b + q + 2 * c * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_off_all_cuts : rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsOffAllCuts .complex := rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  obtain ⟨hc0, hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have hs1 := L.root_sq _ hr
  generalize I.root (d + f * x ^ 2) 2 = s at *
  generalize hqv : I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hf : (b + -1 * q + 2 * c * x) * (b + q + 2 * c * x) = 4 * c * (a + b * x + c * x ^ 2) := by
    linear_combination -hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) hc0) hp)
  have hd1 := mul_ne_zero hf1 hs
  have hd2 := mul_ne_zero hf2 hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + -1 * q + 2 * c * x) *
      (b + q + 2 * c * x)) := by
    rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 h1 h2 hp hd1 hd2 hqv hr
  generalize e1 : b + -1 * q + 2 * c * x = D1 at *
  generalize e2 : b + q + 2 * c * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_off_all_cuts : rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.conditions rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.body rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.result rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize I.root ((c * d + -1 * a * f) ^ 2 + -1 * (b * d + -1 * a * e) * (c * e + -1 * b * f)) 2 = q at *
  clear h2q
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  field_simp
  ring

theorem rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_off_all_cuts : rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsOffAllCuts .complex := rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.conditions rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.body rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.result rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize I.root ((c * d + -1 * a * f) ^ 2 + a * c * e ^ 2) 2 = q at *
  clear h2q
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  field_simp
  ring

theorem rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_off_all_cuts : rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsOffAllCuts .complex := rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (d + f * x ^ 2) 2 = s at *
  generalize I.root ((c * d + -1 * a * f) ^ 2 + b ^ 2 * d * f) 2 = q at *
  clear h2q
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  field_simp
  ring

theorem rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_off_all_cuts : rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.conditions rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.body rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.result rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have hs1 := L.root_sq _ hr
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize hqv : I.root (-1 * a * c) 2 = q at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq (by rw [hs1, mul_zero])
  have hf : (-1 * q + c * x) * (q + c * x) = c * (a + c * x ^ 2) := by linear_combination -hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero hc0 hp)
  have hd1 := mul_ne_zero hf1 hs
  have hd2 := mul_ne_zero hf2 hs
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + c * x ^ 2 = c⁻¹ * ((-1 * q + c * x) * (q + c * x)) := by rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 h1 h2 hp hd1 hd2 hqv hr h2q
  generalize e1 : -1 * q + c * x = D1 at *
  generalize e2 : q + c * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_off_all_cuts : rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsOffAllCuts .complex := rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
