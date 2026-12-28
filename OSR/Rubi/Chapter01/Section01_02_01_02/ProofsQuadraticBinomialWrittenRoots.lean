module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedUnreleasedRule130AndVersion4_16Rule125
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Splitting a quadratic binomial into its two root factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Split the quadratic binomial when its two root factors admit the stated power branch. -/
def rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot : CalculusRule := { rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients with
  id := "integration.rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:125"
  conditions := [.gt (.var "a") (.int 0),
    .defined (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))] }

/-- The heads `rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.heads : List OSR.HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.conditions rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.body rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.result rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot, rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, DefinednessConditionsHold, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨ha, -⟩ := hc
  have h4 : I.rootDefined (-1 * c) 2 := by tauto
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

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot_holds_real :
    rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.heads],
    fun E _ => rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot_holds_off_all_cuts :
    rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.heads],
    fun E _ => rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot_holds_complex :
    rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "p"]
    [("c", [([], 4)]), ("d", [([], -2)]), ("x", [([], -2)])]
    rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveCenterAndRoot_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

/-- Split the quadratic binomial when its two root factors admit the stated power branch. -/
def rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots : CalculusRule := { rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients with
  id := "integration.rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:125"
  conditions := [.int (.var "p"),
    .defined (.app2 .root (.var "a") (.int 2)),
    .defined (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))] }

/-- The heads `rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.heads : List OSR.HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.conditions rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.body rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.result rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots, rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, DefinednessConditionsHold, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -, -⟩ := hc
  have h4 : I.rootDefined (-1 * c) 2 := by tauto
  obtain ⟨h1, h2⟩ := hF
  have h5 := L.root_sq _ h4
  have h6 : I.rootDefined a 2 := by tauto
  have h7 := L.root_sq _ h6
  generalize I.root (-1 * c) 2 = r at *
  generalize I.root a 2 = s at *
  have h9 : a + c * x ^ 2 = (s + r * x) * (s + -1 * r * x) := by
    linear_combination -h7 + x ^ 2 * h5
  rw [h9] at h2 ⊢
  have hn := L.pow.ne_zero _ _ h2
  have hA := L.pow.int_defined (s + r * x) k (left_ne_zero_of_mul hn)
  have hB := L.pow.int_defined (s + -1 * r * x) k (right_ne_zero_of_mul hn)
  refine ⟨⟨⟨h1, ⟨h6, h4⟩, hA⟩, ⟨h6, h4⟩, hB⟩, ?_⟩
  simp only [L.pow.pow_int, mul_zpow, mul_assoc]

def rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots : CalculusRule := { rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients with
  id := "integration.rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:125"
  conditions := [.defined (.app2 .root (.var "a") (.int 2)),
    .defined (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))] }

/-- The heads `rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots.heads : List OSR.HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots_holds_real : rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env _ hv x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithDefinedRealRoots, rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingAnyCoefficients, DefinednessConditionsHold, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hv hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  have h4 : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (-1 * c) 2 := by tauto
  obtain ⟨h1, h2⟩ := hF
  have h5 := L.root_sq _ h4
  have h6 : (FieldInterpretation.real.withHeadInterpretation E).rootDefined a 2 := by tauto
  have h7 := L.root_sq _ h6
  generalize (FieldInterpretation.real.withHeadInterpretation E).root (-1 * c) 2 = r at *
  have hs : 0 ≤ (FieldInterpretation.real.withHeadInterpretation E).root a 2 := by
    change 0 ≤ Real.sqrt a
    exact Real.sqrt_nonneg _
  generalize (FieldInterpretation.real.withHeadInterpretation E).root a 2 = s at *
  have h9 : a + c * x ^ 2 = (s + r * x) * (s + -1 * r * x) := by
    linear_combination -h7 + x ^ 2 * h5
  rw [h9] at h2 ⊢
  rcases h2 with hp | ⟨hn, k, rfl⟩
  · obtain ⟨hA, hB⟩ : 0 < s + r * x ∧ 0 < s + -1 * r * x := by
      rcases (mul_pos_iff.mp (show 0 < (s + r * x) * (s + -1 * r * x) from hp)) with h | h
      · exact h
      · exfalso
        linarith [h.1, h.2]
    refine ⟨⟨⟨h1, ⟨h6, h4⟩, Or.inl hA⟩, ⟨h6, h4⟩, Or.inl hB⟩, ?_⟩
    change _ * Real.rpow (s + r * x) p * Real.rpow (s + -1 * r * x) p =
      _ * Real.rpow ((s + r * x) * (s + -1 * r * x)) p
    exact (mul_assoc _ _ _).trans (congrArg (_ * ·) (Real.mul_rpow hA.le hB.le).symm)
  · have hA := L.pow.int_defined (s + r * x) k (left_ne_zero_of_mul hn)
    have hB := L.pow.int_defined (s + -1 * r * x) k (right_ne_zero_of_mul hn)
    refine ⟨⟨⟨h1, ⟨h6, h4⟩, hA⟩, ⟨h6, h4⟩, hB⟩, ?_⟩
    simp only [L.pow.pow_int, mul_zpow, mul_assoc]

private theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots_holds_off_all_cuts :
    rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.heads],
    fun E _ => rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots_holds_complex : rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "p"] [("a", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02Version4_16Rule125LinearPowerTimesQuadraticBinomialPowerRewritingWithIntegralOrderAndRoots_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
