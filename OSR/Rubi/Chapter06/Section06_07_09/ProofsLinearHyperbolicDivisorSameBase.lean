module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule001LinearPowerTimesSinhPowerOverLinearInSinhExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule002LinearPowerTimesCoshPowerOverLinearInCoshExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansion
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Division by a linear polynomial in one hyperbolic function

Divide the numerator by that polynomial after moving one or two integer
increments of the hyperbolic power into it. The exponent itself can have
any value for which the original integrand is defined.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate with
  id := "integration.rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:1"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.conditions rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.body rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.result rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions, rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hp : P.powDefined (I.fn .sinh (c + d * x)) n := by tauto
  have hg : I.fn .sinh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow := (L.powDefined_sub_one_iff (p := n)).2 hp
  have he := L.pow_sub_one (p := n) hg
  refine ⟨by tauto, by simp [hc], ?_⟩
  simp only [he]
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * sh ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  ring

theorem rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule001LinearPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws .complex

def rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate with
  id := "integration.rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:2"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.conditions rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.body rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.result rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions, rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionListCopyNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hp : P.powDefined (I.fn .cosh (c + d * x)) n := by tauto
  have hg : I.fn .cosh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow := (L.powDefined_sub_one_iff (p := n)).2 hp
  have he := L.pow_sub_one (p := n) hg
  refine ⟨by tauto, by simp [hc], ?_⟩
  simp only [he]
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * ch ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  ring

theorem rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule002LinearPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .complex

def rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate with
  id := "integration.rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:23"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.conditions rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.body rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.result rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions, rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionListCopyNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  have hp : P.powDefined (I.fn .sinh (c + d * x)) n := by tauto
  have hg : I.fn .sinh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow := (L.powDefined_sub_one_iff (p := n)).2 hp
  have he := L.pow_sub_one (p := n) hg
  refine ⟨by tauto, by simp [hc], ?_⟩
  simp only [he]
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * sh ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  ring

theorem rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule023LinearPowerTimesCoshPowerTimesSinhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws .complex

def rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate with
  id := "integration.rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:24"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.conditions rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.body rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.result rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions, rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  have hp : P.powDefined (I.fn .cosh (c + d * x)) n := by tauto
  have hg : I.fn .cosh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow := (L.powDefined_sub_one_iff (p := n)).2 hp
  have he := L.pow_sub_one (p := n) hg
  refine ⟨by tauto, by simp [hc], ?_⟩
  simp only [he]
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * ch ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  ring

theorem rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule024LinearPowerTimesSinhPowerTimesCoshPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .complex

def rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate with
  id := "integration.rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:25"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions.conditions rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions.body rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions.result rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions, rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionListCopyNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  have hp : P.powDefined (I.fn .sinh (c + d * x)) p := by tauto
  have hg : I.fn .sinh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow := (L.powDefined_sub_one_iff (p := p)).2 hp
  have he := L.pow_sub_one (p := p) hg
  refine ⟨by tauto, by simp [hc], ?_⟩
  simp only [he]
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * sh ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  ring

theorem rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule025LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws .complex

end OSR.Rubi
