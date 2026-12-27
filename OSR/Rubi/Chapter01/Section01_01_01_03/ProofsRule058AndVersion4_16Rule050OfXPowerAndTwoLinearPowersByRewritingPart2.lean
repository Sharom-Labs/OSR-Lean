module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRule058AndVersion4_16Rule050
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients.conditions rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients.body
      rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients.result rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq, rfl, ha, hc⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hj := L.conj (a + b * x) (c + d * x) a c n
    (ha.elim Or.inl fun ha => hc.imp_right fun hc => ⟨ha, hc⟩) (by linear_combination x * hq)
  have e : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by linear_combination -x * hq
  rw [e]
  have h := hj.1.2 ⟨H1, H2⟩
  exact ⟨⟨h, H3⟩, by rw [hj.2 h]⟩

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_real : rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_off_all_cuts : rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients.HoldsOffAllCuts .complex :=
  rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_complex : rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_off_all_cuts

/-- Over ℝ, the power of a product is the product of the powers wherever both have a value. -/
theorem Section01_01_01_03.real_mul_pow {u v p : ℝ} (hu : PowerExtension.real.powDefined u p)
    (hv : PowerExtension.real.powDefined v p) : PowerExtension.real.powDefined (u * v) p ∧
      PowerExtension.real.pow (u * v) p = PowerExtension.real.pow u p * PowerExtension.real.pow v p := by
  have h : (∃ k : ℤ, p = k) ∨ FieldInterpretation.real.lt 0 u := hu.elim .inr fun h => .inl h.2
  rcases h with ⟨k, rfl⟩ | h
  · have h0 := mul_ne_zero (PowerDerivativeLaws.real.ne_zero _ _ hu) (PowerDerivativeLaws.real.ne_zero _ _ hv)
    exact ⟨PowerDerivativeLaws.real.int_defined _ k h0, by simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]⟩
  · have h1 := InterpretationLawsNearPoint.real.scale_mul u v p (.inr h) (ne_of_gt h) hv
    exact ⟨h1, (InterpretationLawsNearPoint.real.scale u v p (.inr h) h1).2.2⟩

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients_holds_real_with_heads_aux : ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients.conditions rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients.body rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients.result
    rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients.integrals := by
  refine InterpretationLawsNearPoint.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have e : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by linear_combination -x * hq
  rw [e]
  have h := Section01_01_01_03.real_mul_pow H1 H2
  exact ⟨⟨h.1, H3⟩, by rw [h.2]⟩

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients_holds_real : rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients_holds_real_with_heads_aux

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_real : rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewritingAnyCoefficients.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_real

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_complex : rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewritingAnyCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingAnyCoefficients_holds_off_all_cuts

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewritingRealCoefficients_holds_real : rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewritingRealCoefficients.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewritingRealCoefficients_holds_real

end OSR.Rubi
