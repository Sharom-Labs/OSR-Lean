module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules005To029
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hpow : ∀ u : 𝕜, I.rootDefined u 2 → u ≠ 0 → P.powDefined u 3⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients.conditions rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients.body rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients.result rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, ⟨Ha, -⟩, Hb, -⟩ := hc
  have Hg1 := hpow _ Ha H1
  have Hg2 := hpow _ Hb H2
  have hn1 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
        * x ^ 2) * h + -x ^ 3
        * L.root_power_pow_eq_self (p := 3⁻¹) Hg2 3 (by norm_num) + -1 * L.root_power_pow_eq_self (p := 3⁻¹) Hg1 3 (by norm_num))
  have hn2 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ + P.pow b 3⁻¹ * x) * h + -x ^ 3
        * L.root_power_pow_eq_self (p := 3⁻¹) Hg2 3 (by norm_num) + -1 * L.root_power_pow_eq_self (p := 3⁻¹) Hg1 3 (by norm_num))
  have hn4 : P.pow a 3⁻¹ ^ 2 + -1 * P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨Or.inr Hg1, Or.inr Hg2⟩, hn2⟩,
      ⟨Or.inr Hg1, Or.inr Hg2⟩, ⟨⟨Or.inr Hg1,
      Or.inr Hg1, Or.inr Hg2⟩, Or.inr Hg2⟩, hn4⟩,
      ⟨⟨Or.inr Hg1,
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne Hg1)))⟩,
      Or.inr Hg1,
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne Hg1)))⟩, ?_⟩
  have hx1 : P.pow b 3⁻¹ ≠ 0 := (L.pow_ne Hg2)
  have hx2 : P.pow a 3⁻¹ ≠ 0 := (L.pow_ne Hg1)
  have hs1 := L.root_power_pow_eq_self (p := 3⁻¹) Hg1 3 (by norm_num)
  have hs2 := L.root_power_pow_eq_self (p := 3⁻¹) Hg2 3 (by norm_num)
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

theorem rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients_holds_real : rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real fun _ h h0 => Or.inl (lt_of_le_of_ne h.2 (Ne.symm h0))

theorem rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex :=
  rubi01_01_03_01Rule005OneOverCubicBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex fun _ h h0 => Or.inl (h.2.resolve_right h0)

theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients.conditions rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients.body rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients.result rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, ⟨H3, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, Or.inr (Hp _)⟩, H4, H5⟩, ⟨H1, Or.inr (Hp _)⟩, H4, H5⟩, ?_⟩
  ring

theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients_holds_real : rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
