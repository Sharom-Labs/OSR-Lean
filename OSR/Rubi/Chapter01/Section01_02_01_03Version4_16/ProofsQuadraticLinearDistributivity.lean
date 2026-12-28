module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules046To069
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Distributivity over a linear factor -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI v4.16 #2: only the source integrand needs to be defined. -/
def rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity : CalculusRule := { rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion with
  id := "integration.rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:2"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.conditions rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.body rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.result rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity, rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hF ⊢
  generalize env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow (x) m * (x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H8⟩, hp1.1, H8⟩, ?_⟩
  generalize P.pow (x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  field_simp

theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_real : rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_complex : rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule002XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_of_laws InterpretationLaws.complex


/-- RUBI v4.16 #46: only the source integrand needs to be defined. -/
def rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity : CalculusRule := { rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion with
  id := "integration.rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:46"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.conditions rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.body rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.result rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity, rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hF ⊢
  generalize env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨H7, H8⟩ := hF
  have he : e ≠ 0 := by
    intro h
    exact L.pow.ne_zero _ _ H7 (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H8⟩, hp1.1, H8⟩, he, ?_⟩
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  field_simp

theorem rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_real : rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_complex : rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansionByDistributivity_holds_of_laws InterpretationLaws.complex


/-- RUBI v4.16 #68: only the source integrand needs to be defined. -/
def rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity : CalculusRule := { rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:68"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity.conditions rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity.body rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity.result rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity, rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H7, H8⟩ := hF
  refine ⟨⟨H7, H8⟩, ?_⟩
  ring

theorem rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity_holds_real : rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity_holds_complex : rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewritingByDistributivity_holds_of_laws InterpretationLaws.complex


/-- RUBI v4.16 #69: only the source integrand needs to be defined. -/
def rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity : CalculusRule := { rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:69"
  conditions := [] }

theorem rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity.conditions rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity.body rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity.result rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity, rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨H6, H7⟩ := hF
  refine ⟨⟨H6, H7⟩, ?_⟩
  ring

theorem rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity_holds_real : rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity_holds_complex : rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewritingByDistributivity_holds_of_laws InterpretationLaws.complex


end

end OSR.Rubi
