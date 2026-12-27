module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule064
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.conditions rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.body rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.result rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hs, ha0, ⟨-, h4⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + r * x) * (1 + -1 * r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 ⊢
  obtain ⟨h8, h9, h10⟩ := L.scale _ _ p hs h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + r * x) (1 + -1 * r * x) 1 1 p (.inr ⟨h11, h11⟩) (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  exact ⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h8, by rw [h10, h12.2 h9]; ring⟩

theorem rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_real : rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsForAllExponents .real := rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_off_all_cuts : rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients.HoldsOffAllCuts .complex := rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

end OSR.Rubi
