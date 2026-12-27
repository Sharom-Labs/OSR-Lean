module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule009LinearPowerTimesCoshPowerOverLinearInSinhExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule010LinearPowerTimesSinhPowerOverLinearInCoshExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule014LinearPowerTimesTanhPowerOverLinearInCoshExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansion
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

def rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate with
  id := "integration.rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:9"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions.conditions rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions.body rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions.result rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions, rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hp : P.powDefined (I.fn .cosh (c + d * x)) n := by tauto
  have hg : I.fn .cosh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow : P.powDefined (I.fn .cosh (c + d * x)) (n + -2) :=
    L.pow.defined_of_eq_add_int (-2) hp (by push_cast; ring)
  have he := L.pow_sub_ofNat (p := n) hg 2
  refine ⟨by tauto, by simp [hc], ?_⟩
  have hsq := L.fn.hsq (c + d * x)
  simp only [he]
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * sh ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  linear_combination -b ^ 2 * U * P.pow ch n * hsq

theorem rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule009LinearPowerTimesCoshPowerOverLinearInSinhExpansionWithDenominatorConditions_holds_of_laws .complex

def rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate with
  id := "integration.rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:10"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions.conditions rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions.body rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions.result rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions, rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hp : P.powDefined (I.fn .sinh (c + d * x)) n := by tauto
  have hg : I.fn .sinh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow : P.powDefined (I.fn .sinh (c + d * x)) (n + -2) :=
    L.pow.defined_of_eq_add_int (-2) hp (by push_cast; ring)
  have he := L.pow_sub_ofNat (p := n) hg 2
  refine ⟨by tauto, by simp [hc], ?_⟩
  have hsq := L.fn.hsq (c + d * x)
  simp only [he]
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * ch ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  linear_combination b ^ 2 * U * P.pow sh n * hsq

theorem rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule010LinearPowerTimesSinhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .complex

def rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate with
  id := "integration.rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:14"
  conditions := [.ne (.var "a") (.int 0)] }

theorem rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.conditions rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.body rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.result rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions, rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionListCopyNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hp : P.powDefined (I.fn .tanh (c + d * x)) n := by tauto
  have hg : I.fn .tanh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow := (L.powDefined_sub_one_iff (p := n)).2 hp
  have he := L.pow_sub_one (p := n) hg
  have hh : I.fnDefined .tanh (c + d * x) := by tauto
  have hsh := L.sinh_defined (c + d * x)
  have hcos0 := L.fn.tanh_ne _ hh
  have htan := L.fn.tanh_eq (c + d * x)
  refine ⟨by tauto, by simp [hc], ?_⟩
  simp only [he]
  rw [htan]
  have hsin0 := (mul_ne_zero_iff.mp (htan ▸ hg)).1
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * ch ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  have hlin' : ch * b + a ≠ 0 := by simpa [add_comm, mul_comm] using hlin
  linear_combination -U * P.pow (sh / ch) n * (mul_inv_cancel₀ hlin')

theorem rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule014LinearPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .complex

def rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions : CalculusRule := { rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate with
  id := "integration.rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:30"
  conditions := [.ne (.var "a") (.int 0)] }

theorem rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.conditions rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.body rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.result rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions, rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  have hp : P.powDefined (I.fn .tanh (c + d * x)) n := by tauto
  have hg : I.fn .tanh (c + d * x) ≠ 0 := L.pow.ne_zero _ _ hp
  have hpow := (L.powDefined_sub_one_iff (p := n)).2 hp
  have he := L.pow_sub_one (p := n) hg
  have hh : I.fnDefined .tanh (c + d * x) := by tauto
  have hsh := L.sinh_defined (c + d * x)
  have hcos0 := L.fn.tanh_ne _ hh
  have htan := L.fn.tanh_eq (c + d * x)
  have hsp : P.powDefined (I.fn .sinh (c + d * x)) p := by tauto
  have hsp' := L.pow.defined_of_eq_add_int 1 hsp (show p + 1 = p + (1 : ℤ) by simp)
  have hep := L.pow.pow_eq_pow_mul_of_eq_add_nat (L.pow.ne_zero _ _ hsp) (p + 1) p 1 (by simp)
  refine ⟨by tauto, by simp [hc], ?_⟩
  simp only [he, hep, pow_one]
  rw [htan]
  have hsin0 := (mul_ne_zero_iff.mp (htan ▸ hg)).1
  generalize I.fn .sinh (c + d * x) = sh at *
  generalize I.fn .cosh (c + d * x) = ch at *
  generalize P.pow (e + f * x) m = U at *
  have hlin : a + b * ch ≠ 0 := by tauto
  field_simp [mul_inv_rev]
  have hlin' : ch * b + a ≠ 0 := by simpa [add_comm, mul_comm] using hlin
  linear_combination -U * P.pow sh p * P.pow (sh / ch) n * (mul_inv_cancel₀ hlin')

theorem rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_real : rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .real

theorem rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_complex : rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_07_09Rule030LinearPowerTimesSinhPowerTimesTanhPowerOverLinearInCoshExpansionWithDenominatorConditions_holds_of_laws .complex

end OSR.Rubi
