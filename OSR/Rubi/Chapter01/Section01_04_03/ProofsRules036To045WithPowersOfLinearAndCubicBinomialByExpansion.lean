module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_04_03.ProofsCubicRootOverLinearExpansions -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_04_03.ProofsNestedSquareRootSubstitution -- shake: keep (proof discovery)
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.conditions rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.body rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.result rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => H9 (by linear_combination (c + d * x) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5),
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)⟩, ?_⟩
  have hn3 : c + d * x ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * x ^ 3) 2 * h)
  have hn4 : c + d * x ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + b * x ^ 3) 2 = X1 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_real : rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.HoldsForAllExponents .real := rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_complex : rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule039LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.4.3 #83, with b a^(-1) > 0. -/
def rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 203264
  description := "RUBI 1.4.3 #83"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:83" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#83"

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.conditions rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.body rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.result rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hq_1 : a * P.pow (b * a⁻¹) 3⁻¹ ^ 3 = b := by
    rw [L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg1) 3 (by norm_num)]; field_simp
  have hn1 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => H8 (by linear_combination (c + d * x) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H7 hn1
  have hn3 : -a - b * x ^ 3 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x ^ 3) 2 * h + 1 * L.root_sq _ H7)
  have hn6 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => H1 (by
    linear_combination ((b * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) ^ 2 * (P.pow (b * a⁻¹) 3⁻¹ ^ 4
        * c ^ 4 + 2 * P.pow (b * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2
        * d ^ 2 - 4 * P.pow (b * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * h + -(c ^ 3 * (P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * a * c ^ 3 - 20 * a * d ^ 3 + b * c ^ 3)) * hq_1 + ((-a + b
        * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d - 2 * d ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 4 * c ^ 4 + 2 * P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 * d ^ 2 - 4 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * L.root_sq _ H7)
  have hn7 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : P.pow (b * a⁻¹) 3⁻¹ * c - d * I.root 3 2 - d ≠ 0 := fun h => hn7 (by
    linear_combination (P.pow (b * a⁻¹) 3⁻¹ * c + d * I.root 3 2 - d) * h + d ^ 2
        * L.root_sq _ (L.rootDefined_ofNat 3))
  have hn9 : (1 + I.root 3 2) * d + -1 * c * P.pow (b
      * a⁻¹) 3⁻¹ ≠ 0 := fun h => hn8 (by linear_combination -h)
  refine ⟨⟨⟨H7, hn4⟩, ⟨(L.rootDefined_ofNat 3), H4, Or.inr (L.powDefined_of_pos Hg1)⟩, H7, H8⟩, ⟨⟨⟨H4,
      Or.inr (L.powDefined_of_pos Hg1)⟩, ⟨(L.rootDefined_ofNat 3), H4, Or.inr (L.powDefined_of_pos Hg1)⟩, hn9⟩,
      ⟨(L.rootDefined_ofNat 3), H4, Or.inr (L.powDefined_of_pos Hg1)⟩, hn9⟩, ?_⟩
  have hn10 : c + d * x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 3) 2 * h)
  have hn11 : c + d * x ≠ 0 := fun h => hn10 (by linear_combination h)
  generalize I.root (a + b * x ^ 3) 2 = X1 at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = X2 at *
  generalize I.root 3 2 = X3 at *
  generalize eD1 : (1 + X3) * d + -1 * c * X2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_real : rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_complex : rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.complex

/-- RUBI 1.4.3 #91, with b a^(-1) > 0. -/
def rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "e") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "e") (.int 3))) (.pow (.var "f") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "f") (.int 6)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 203272
  description := "RUBI 1.4.3 #91"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:91" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#91"

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.conditions rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.body rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.result rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, Hg1⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hq_1 : a * P.pow (b * a⁻¹) 3⁻¹ ^ 3 = b := by
    rw [L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg1) 3 (by norm_num)]; field_simp
  have hn1 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => H11 (by linear_combination (c + d * x) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H10 hn1
  have hn3 : -a - b * x ^ 3 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x ^ 3) 2 * h + 1 * L.root_sq _ H10)
  have hn6 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => H2 (by
    linear_combination ((b * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) ^ 2 * (P.pow (b * a⁻¹) 3⁻¹ ^ 4
        * c ^ 4 + 2 * P.pow (b * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2
        * d ^ 2 - 4 * P.pow (b * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * h + -(c ^ 3 * (P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * a * c ^ 3 - 20 * a * d ^ 3 + b * c ^ 3)) * hq_1 + ((-a + b
        * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d - 2 * d ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 4 * c ^ 4 + 2 * P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 * d ^ 2 - 4 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * L.root_sq _ H10)
  have hn7 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : P.pow (b * a⁻¹) 3⁻¹ * c - d * I.root 3 2 - d ≠ 0 := fun h => hn7 (by
    linear_combination (P.pow (b * a⁻¹) 3⁻¹ * c + d * I.root 3 2 - d) * h + d ^ 2
        * L.root_sq _ (L.rootDefined_ofNat 3))
  have hn9 : (1 + I.root 3 2) * d + -1 * c * P.pow (b
      * a⁻¹) 3⁻¹ ≠ 0 := fun h => hn8 (by linear_combination -h)
  refine ⟨⟨⟨H10, hn4⟩, ⟨(L.rootDefined_ofNat 3), H7, Or.inr (L.powDefined_of_pos Hg1)⟩, H10, H11⟩,
      ⟨⟨⟨(L.rootDefined_ofNat 3), H7, Or.inr (L.powDefined_of_pos Hg1)⟩, ⟨(L.rootDefined_ofNat 3), H7,
      Or.inr (L.powDefined_of_pos Hg1)⟩, hn9⟩, ⟨(L.rootDefined_ofNat 3), H7, Or.inr (L.powDefined_of_pos Hg1)⟩, hn9⟩, ?_⟩
  have hn10 : c + d * x ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x ^ 3) 2 * h)
  have hn11 : c + d * x ≠ 0 := fun h => hn10 (by linear_combination h)
  generalize I.root (a + b * x ^ 3) 2 = X1 at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = X2 at *
  generalize I.root 3 2 = X3 at *
  generalize eD1 : (1 + X3) * d + -1 * c * X2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_real : rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_complex : rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.conditions rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.body rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.result rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨-, hq, -, -, hc0, hd, ha, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : b * c ^ 3 + -1 * 28 * a * d ^ 3 ≠ 0 := fun h =>
    mul_ne_zero (by norm_num : (216 : 𝕜) ≠ 0) (pow_ne_zero 2 (mul_ne_zero ha (pow_ne_zero 3 hd)))
      (by linear_combination hq - (b * c ^ 3 + 8 * a * d ^ 3) * h)
  have h4 := mul_ne_zero (mul_ne_zero hc0 hd) h3
  obtain ⟨h5, h6⟩ := mul_ne_zero_iff.1 h2
  refine ⟨⟨⟨h1, h6⟩, h1, h2⟩, ⟨h4, h4⟩, ?_⟩
  generalize I.root (a + b * x ^ 3) 2 = X at *
  generalize eA : c + d * x = A at *
  generalize eB : b * c ^ 3 + -1 * 28 * a * d ^ 3 = B at *
  field_simp
  subst eA eB
  ring

theorem rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_real : rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.HoldsForAllExponents .real := rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_complex : rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
