module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules001To048AndUnreleasedRules025To040AndVersion4_16Rules007To018
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules029To055AndUnreleasedRules041To042AndVersion4_16Rules002To004
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.QuadraticRootQuotient

@[expose] public section
noncomputable section

/-! # Separating a reciprocal square root from the same powered quartic -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the written square root requires a restriction on the source order. -/
def rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder : CalculusRule := { rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting with
  id := "integration.rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:41"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .nint (.var "p")] }

noncomputable def rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads : List HeadSemantics := rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads

theorem rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (R : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.conditions rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.body rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.result rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder, rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, hp⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  obtain ⟨hr, hr0, hs, hv⟩ := L.pow_add_half_eq_mul_sqrt R H13 hp
  refine ⟨⟨⟨hr, hr0⟩, ⟨⟨H10, H11⟩, H12⟩, hs⟩, ?_⟩
  rw [hv]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = U
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = S at hr0 ⊢
  field_simp

theorem rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.realWithHeads E)
        (fun _ _ hv hp => real_root_defined_of_power hp hv)⟩

theorem rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule041PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)
        (fun _ _ hv hp => complex_root_defined_of_power hp hv)⟩

/-- Only the written square root requires a restriction on the source order. -/
def rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder : CalculusRule := { rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting with
  id := "integration.rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:42"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .nint (.var "p")] }

noncomputable def rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads : List HeadSemantics := rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads

theorem rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (R : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.conditions rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.body rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.result rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder, rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨-, hp⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  obtain ⟨hr, hr0, hs, hv⟩ := L.pow_add_half_eq_mul_sqrt R H12 hp
  refine ⟨⟨⟨hr, hr0⟩, ⟨⟨H9, H10⟩, H11⟩, hs⟩, ?_⟩
  rw [hv]
  generalize P.pow (a + c * x ^ 4) p = U
  generalize I.root (a + c * x ^ 4) 2 = S at hr0 ⊢
  field_simp

theorem rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.realWithHeads E)
        (fun _ _ hv hp => real_root_defined_of_power hp hv)⟩

theorem rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule042PolynomialTimesXPowerTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)
        (fun _ _ hv hp => complex_root_defined_of_power hp hv)⟩

/-- Only the written square root requires a restriction on the source order. -/
def rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder : CalculusRule := { rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:52"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .nint (.var "p")] }

noncomputable def rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.heads : List HeadSemantics := rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (R : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.conditions rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.body rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.result rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder, rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨-, hp⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  obtain ⟨hr, hr0, hs, hv⟩ := L.pow_add_half_eq_mul_sqrt R H10 hp
  refine ⟨⟨⟨hr, hr0⟩, ⟨H8, H9⟩, hs⟩, ?_⟩
  rw [hv]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = U
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = S at hr0 ⊢
  field_simp

theorem rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.realWithHeads E)
        (fun _ _ hv hp => real_root_defined_of_power hp hv)⟩

theorem rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule052PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)
        (fun _ _ hv hp => complex_root_defined_of_power hp hv)⟩

/-- Only the written square root requires a restriction on the source order. -/
def rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder : CalculusRule := { rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with
  id := "integration.rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:53"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .nint (.var "p")] }

noncomputable def rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads : List HeadSemantics := rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads

theorem rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (R : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.conditions rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.body rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.result rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder, rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, hp⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  obtain ⟨hr, hr0, hs, hv⟩ := L.pow_add_half_eq_mul_sqrt R H9 hp
  refine ⟨⟨⟨hr, hr0⟩, ⟨H7, H8⟩, hs⟩, ?_⟩
  rw [hv]
  generalize P.pow (a + c * x ^ 4) p = U
  generalize I.root (a + c * x ^ 4) 2 = S at hr0 ⊢
  field_simp

theorem rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.realWithHeads E)
        (fun _ _ hv hp => real_root_defined_of_power hp hv)⟩

theorem rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule053PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)
        (fun _ _ hv hp => complex_root_defined_of_power hp hv)⟩

/-- Only the written square root requires a restriction on the source order. -/
def rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder : CalculusRule := { rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting with
  id := "integration.rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:17"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .nint (.var "p")] }

noncomputable def rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads : List HeadSemantics := rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.heads

theorem rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (R : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.conditions rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.body rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.result rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder, rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨-, hp⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  obtain ⟨hr, hr0, hs, hv⟩ := L.pow_add_half_eq_mul_sqrt R H12 hp
  refine ⟨⟨⟨hr, hr0⟩, ⟨H10, H11⟩, hs⟩, ?_⟩
  rw [hv]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = U
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = S at hr0 ⊢
  field_simp

theorem rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.realWithHeads E)
        (fun _ _ hv hp => real_root_defined_of_power hp hv)⟩

theorem rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_02_07Version4_16Rule017PolynomialInXSquaredTimesTwoPolynomialPowersRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)
        (fun _ _ hv hp => complex_root_defined_of_power hp hv)⟩

/-- Only the written square root requires a restriction on the source order. -/
def rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder : CalculusRule := { rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with
  id := "integration.rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:18"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .nint (.var "p")] }

noncomputable def rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads : List HeadSemantics := rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads

theorem rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (R : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.conditions rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.body rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.result rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder, rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, hp⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  obtain ⟨hr, hr0, hs, hv⟩ := L.pow_add_half_eq_mul_sqrt R H10 hp
  refine ⟨⟨⟨hr, hr0⟩, ⟨H8, H9⟩, hs⟩, ?_⟩
  rw [hv]
  generalize P.pow (a + c * x ^ 4) p = U
  generalize I.root (a + c * x ^ 4) 2 = S at hr0 ⊢
  field_simp

theorem rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.realWithHeads E)
        (fun _ _ hv hp => real_root_defined_of_power hp hv)⟩

theorem rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder.heads, rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_02_02_07Version4_16Rule018PolynomialInXSquaredTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingWithNonintegralQuarticOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)
        (fun _ _ hv hp => complex_root_defined_of_power hp hv)⟩

end OSR.Rubi
