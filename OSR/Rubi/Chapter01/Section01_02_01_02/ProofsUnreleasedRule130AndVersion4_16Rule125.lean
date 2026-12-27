module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedUnreleasedRule130AndVersion4_16Rule125
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients.conditions rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients.body rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients.result rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, Hr, -⟩ := hc
  have hn1 : c * (a + c * x ^ 2) ≠ 0 := by
    rw [show c * (a + c * x ^ 2) = c * (a + c * x ^ 2) by ring]
    exact mul_ne_zero (H4) (hF)
  have hn2 : c * x - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : -1 * I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : c * x + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))))
  refine ⟨⟨⟨Hr, hn3⟩, Hr, hn5⟩,
      ⟨⟨Hr, hn6⟩, Hr, hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero Hr (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)))
  have hs1 := L.root_sq _ Hr
  generalize I.root (-1 * a * c) 2 = X1 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : -1 * X1 + c * x = D1 at *
  generalize eD2 : X1 + c * x = D2 at *
  generalize eD3 : X1 ^ 2 / -c + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients_holds_real : rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients.HoldsForAllExponents .real := rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients_holds_off_all_cuts : rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.conditions rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.body rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.result rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, -, ha, -, -, -, h4, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h5 := L.root_sq _ h4
  have h6 := (L.root_of_pos _ ha).1
  have h7 := L.root_sq _ h6
  have h8 := L.root_lt _ ha
  generalize I.root (-1 * c) 2 = r at *
  generalize I.root a 2 = s at *
  have h9 : a + c * x ^ 2 = (s + r * x) * (s + -1 * r * x) := by
    linear_combination -h7 + x ^ 2 * h5
  rw [h9] at h2 ⊢
  have h12 := L.conj (s + r * x) (s + -1 * r * x) s s p (.inr ⟨h8, h8⟩) (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h2
  exact ⟨⟨⟨h1, ⟨h6, h4⟩, h13⟩, ⟨h6, h4⟩, h14⟩, by rw [h12.2 h2]; ring⟩

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_real : rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsOffAllCuts .complex := rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
