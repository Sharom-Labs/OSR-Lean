module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules036To045
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.conditions rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.body rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.result rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, ⟨H6, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, H8⟩ := hF
  have hq_1 : a * P.pow (b * a⁻¹) 3⁻¹ ^ 3 = b := by
    rw [L.root_power_pow_eq_self (p := 3⁻¹) (Hp _) 3 (by norm_num)]; field_simp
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
  refine ⟨⟨⟨H7, hn4⟩, ⟨(L.rootDefined_ofNat 3), H4, Or.inr (Hp _)⟩, H7, H8⟩, ⟨⟨⟨H4,
      Or.inr (Hp _)⟩, ⟨(L.rootDefined_ofNat 3), H4, Or.inr (Hp _)⟩, hn9⟩,
      ⟨(L.rootDefined_ofNat 3), H4, Or.inr (Hp _)⟩, hn9⟩, ?_⟩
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

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_real : rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_04_03Rule036OneOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.conditions rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.body rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.result rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, ⟨H9, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H10, H11⟩ := hF
  have hq_1 : a * P.pow (b * a⁻¹) 3⁻¹ ^ 3 = b := by
    rw [L.root_power_pow_eq_self (p := 3⁻¹) (Hp _) 3 (by norm_num)]; field_simp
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
  refine ⟨⟨⟨H10, hn4⟩, ⟨(L.rootDefined_ofNat 3), H7, Or.inr (Hp _)⟩, H10, H11⟩,
      ⟨⟨⟨(L.rootDefined_ofNat 3), H7, Or.inr (Hp _)⟩, ⟨(L.rootDefined_ofNat 3), H7,
      Or.inr (Hp _)⟩, hn9⟩, ⟨(L.rootDefined_ofNat 3), H7, Or.inr (Hp _)⟩, hn9⟩, ?_⟩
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

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_real : rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_04_03Rule045LinearOverProductOfLinearAndSqrtCubicBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
